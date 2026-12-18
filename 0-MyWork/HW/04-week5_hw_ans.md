# Week 5 Homework

## Exercise 1: An estimate

*Handout section: 1. For all*

Prove: for every real $x$, if $|x|\le 2$, then $|x^2-4|\le 4|x-2|$.

**Proof in words:**

任取 $x$，並假設 $|x|\le 2$。

1. 由 `abs_le` 得到 $-2\le x\le 2$。
2. 兩邊各加 $2$（用 `add_le_add_left`）：$-2+2\le x+2$ 且 $x+2\le 2+2$，即 $0\le x+2\le 4$，所以 $-4\le x+2\le 4$。由 `abs_le.mpr` 得 $|x+2|\le 4$。
3. 因式分解 $x^2-4=(x-2)(x+2)$，用 `congrArg abs (by ring)` 換掉絕對值裡面的式子，再用 `abs_mul` 拆開：
   $$|x^2-4|=|x-2|\,|x+2|.$$
4. 因為 $|x-2|\ge 0$（`abs_nonneg`），把 $|x+2|\le 4$ 乘上 $|x-2|$（`mul_le_mul_of_nonneg_left`）：
   $$|x-2|\,|x+2|\le |x-2|\cdot 4 = 4|x-2|.$$
   這就是要證的。

```lean
example : ∀ x : ℝ, |x| ≤ 2 → |x ^ 2 - 4| ≤ 4 * |x - 2| := by
  intro x hx
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have h_left : (-2 : ℝ) + 2 ≤ x + 2 := add_le_add_left h1 2
  have h_right : x + 2 ≤ 2 + 2 := add_le_add_left h2 2
  have h3 : |x + 2| ≤ 4 :=
    abs_le.mpr ⟨le_trans (by norm_num) h_left, le_trans h_right (by norm_num)⟩
  calc
    |x ^ 2 - 4| = |(x - 2) * (x + 2)| := congrArg abs (by ring)
    _ = |x - 2| * |x + 2| := abs_mul _ _
    _ ≤ |x - 2| * 4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ = 4 * |x - 2| := by ring
```

---

## Exercise 2.2: The limit of $x^2$

*Handout section: 1. For all, "Order of quantifiers: the definition of a limit"*

Prove: if $f(x)=x^2$ for every real $x$, then $\displaystyle\lim_{x\to 2}f(x)=4$.

**Proof in words:**

1. 任取 $\varepsilon>0$。取 $\delta=\min(1,\varepsilon/5)$。因為 $0<1$ 且 $0<\varepsilon/5$（`div_pos`），由 `lt_min` 得 $\delta>0$。
2. 任取 $x$，假設 $0<|x-2|<\delta$（左邊這條其實用不上，它只是排除 $x=2$ 本身）。
3. 由 $ |x-2|<\min(1,\varepsilon/5)$，配合 `min_le_left`、`min_le_right` 和 `lt_of_lt_of_le`，同時得到 $|x-2|<1$ 且 $|x-2|<\varepsilon/5$。
4. 由 $|x-2|<1$，用 `abs_lt` 得 $-1<x-2<1$，即 $1<x<3$（兩邊各加 $2$），所以 $-5<x+2<5$，也就是 $|x+2|<5$。
5. 估計：
   $$|f(x)-4|=|x^2-4|=|x-2|\,|x+2|\le |x-2|\cdot 5 < \frac{\varepsilon}{5}\cdot 5=\varepsilon.$$
   第一步用 $f(x)=x^2$ 與 `congrArg abs`、`abs_mul`；$\le$ 那一步用 `mul_le_mul_of_nonneg_left`（配 `le_of_lt` 把 $|x+2|<5$ 變成 $\le$，以及 `abs_nonneg`）；$<$ 那一步用 `mul_lt_mul_of_pos_right`。

```lean
def Limit (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < |x - a| ∧ |x - a| < δ → |f x - L| < ε

example {f : ℝ → ℝ} (hf : ∀ x, f x = x ^ 2) : Limit f 2 4 := by
  intro ε hε
  use min 1 (ε / 5)
  constructor
  · exact lt_min (by norm_num) (div_pos hε (by norm_num))
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    have h1a : |x - 2| < 1 := lt_of_lt_of_le h1 (min_le_left 1 (ε / 5))
    have h1b : |x - 2| < ε / 5 := lt_of_lt_of_le h1 (min_le_right 1 (ε / 5))
    have hx2 : |x + 2| < 5 := by
      obtain ⟨hl, hr⟩ := abs_lt.mp h1a
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    rw [hf x]
    calc
      |x ^ 2 - 4| = |(x - 2) * (x + 2)| := congrArg abs (by ring)
      _ = |x - 2| * |x + 2| := abs_mul _ _
      _ ≤ |x - 2| * 5 := mul_le_mul_of_nonneg_left (le_of_lt hx2) (abs_nonneg _)
      _ < (ε / 5) * 5 := mul_lt_mul_of_pos_right h1b (by norm_num)
      _ = ε := by ring
```

---

## Exercise 3.2: Smaller than every positive number

*Handout section: 2. Not, "Three ways to use a contradiction"*

Prove: if $|a|<\varepsilon$ for every $\varepsilon>0$, then $a=0$.

**Proof in words:**

用反證法：假設 $a\ne 0$。由 `abs_pos` 得 $0<|a|$，所以可以把 $\varepsilon=|a|$ 代入假設，得到 $|a|<|a|$，這是不可能的（`lt_irrefl`）。因此 $a=0$。

```lean
example {a : ℝ} (h : ∀ ε > 0, |a| < ε) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| := abs_pos.mpr ha
  have hlt : |a| < |a| := h |a| hpos
  exact lt_irrefl _ hlt
```

---

## Exercise 4.2: The barber paradox

*Handout section: 3. If and only if*

**Proof in words:**

假設理髮師 $b$ 滿足：對每個人 $x$，「$b$ 替 $x$ 刮鬍子」當且僅當「$x$ 不替自己刮鬍子」。把這條規則用在 $b$ 自己身上（$x=b$）：

$$b\text{ 替自己刮鬍子} \iff b\text{ 不替自己刮鬍子}.$$

1. 先證「$b$ 不替自己刮鬍子」：假設 $b$ 替自己刮鬍子，用 $\iff$ 的 $\Rightarrow$ 方向（`.mp`）就得到「$b$ 不替自己刮鬍子」，跟假設本身矛盾。
2. 再用 $\Leftarrow$ 方向（`.mpr`）：既然 $b$ 不替自己刮鬍子，就得到「$b$ 替自己刮鬍子」。
3. 兩個結論互相矛盾，所以這樣的理髮師不可能存在。

```lean
example {Man : Type} (shaves : Man → Man → Prop) (b : Man)
    (h : ∀ x, shaves b x ↔ ¬ shaves x x) : False := by
  have hb : ¬ shaves b b := by
    intro hb_self
    exact (h b).mp hb_self hb_self
  exact hb ((h b).mpr hb)
```
