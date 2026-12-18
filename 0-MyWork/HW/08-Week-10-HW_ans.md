# Week 10 HW ans

## 2

**Claim.** $A\cap B=A\cup B\iff A=B$。

**Proof.**
($\Rightarrow$) 假設 $A\cap B=A\cup B$，記為 $h$。\
要證 $A=B$，令 $x$ 任意，證 $x\in A\iff x\in B$（`ext x`）。\
設 $x\in A$。\
則 $x\in A\cup B$（取左邊，`Or.inl hA`）。\
由 $h$ 把右邊換回左邊（`rw [← h] at hx`），得 $x\in A\cap B$。\
所以 $x\in B$（取交集的第二部分 `hx.2`）。\
設 $x\in B$。\
則 $x\in A\cup B$（取右邊，`Or.inr hB`）。\
同理得 $x\in A\cap B$。\
所以 $x\in A$（取交集的第一部分 `hx.1`）。\
因此 $A=B$。

($\Leftarrow$) 假設 $A=B$，記為 $h$。\
把 $B$ 換成 $A$（`rw [h]`），目標變成 $A\cap A=A\cup A$。\
兩邊都是 $A$，所以 `simp` 完成。 ∎

```lean
example {α : Type} (A B : Set α) : A ∩ B = A ∪ B ↔ A = B := by
  constructor
  · intro h
    ext x
    constructor
    · intro hA
      have hx : x ∈ A ∪ B := Or.inl hA
      rw [← h] at hx
      exact hx.2
    · intro hB
      have hx : x ∈ A ∪ B := Or.inr hB
      rw [← h] at hx
      exact hx.1
  · intro h
    rw [h]
    simp
```

---

## 4.1

**Claim.** $\left(\bigcap_i A_i\right)^c=\bigcup_i A_i^c$。

**Proof.**
要證兩個集合相等，令 $x$ 任意，證 $x\in\left(\bigcap_i A_i\right)^c\iff x\in\bigcup_i A_i^c$（`ext x`）。\
經 `simp only [Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion]` 後，目標的意思是：
$\neg(\forall i,\ x\in A_i)\iff\exists i,\ x\notin A_i$。

($\Rightarrow$) 設 $x\notin\bigcap_i A_i$，即 $h:\neg(\forall i,\ x\in A_i)$。\
反證：假設不存在 $i$ 使 $x\notin A_i$，記為 `hne`。\
要對每個 $i$ 證 $x\in A_i$，才會與 $h$ 矛盾（`apply h; intro i`）。\
固定一個 $i$。對 $x\in A_i$ 反證：假設 $hi:x\notin A_i$。\
則 $\langle i,hi\rangle$ 就是「存在 $i$ 使 $x\notin A_i$」，與 `hne` 矛盾。\
所以每個 $i$ 都有 $x\in A_i$，與 $h$ 矛盾。\
因此假設不成立，得到 $\exists i,\ x\notin A_i$，即 $x\in\bigcup_i A_i^c$。

($\Leftarrow$) 設 $\langle i,hi\rangle$ 給出某個 $i$ 與 $hi:x\notin A_i$。\
再假設 $hall:\forall i,\ x\in A_i$，即 $x$ 在每個 $A_i$ 裡。\
取這個 $i$，得 $x\in A_i$（`hall i`）。\
這與 $hi:x\notin A_i$ 矛盾（`exact hi (hall i)`）。\
所以 $x\notin\bigcap_i A_i$，即 $x\in\left(\bigcap_i A_i\right)^c$。 ∎

```lean
example {α ι : Type} (A : ι → Set α) : (⋂ i, A i)ᶜ = ⋃ i, (A i)ᶜ := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion]
  constructor
  · intro h
    by_contra hne
    apply h
    intro i
    by_contra hi
    exact hne ⟨i, hi⟩
  · intro ⟨i, hi⟩ hall
    exact hi (hall i)
```

---

## 4.2

**Claim.** $A\times(B\setminus C)=(A\times B)\setminus(A\times C)$。

**Proof.**
要證兩個集合相等，對任意一對 $(a,b)$ 證左邊 $\iff$ 右邊（`ext ⟨a, b⟩`）。\
經 `simp only [Set.mem_prod, Set.mem_sdiff]` 後，目標的意思是：
$(a\in A\land b\in B\land b\notin C)\iff\left((a\in A\land b\in B)\land\neg(a\in A\land b\in C)\right)$。

($\Rightarrow$) 設 $ha:a\in A$、$hb:b\in B$、$hc:b\notin C$。\
左邊的部分 $(a\in A\land b\in B)$ 由 $\langle ha,hb\rangle$ 給出。\
若 $(a,b)\in A\times C$，其第二分量給 $b\in C$（`h.2`）。\
這與 $hc:b\notin C$ 矛盾，所以 $(a,b)\notin A\times C$（`fun h => hc h.2`）。\
因此 $(a,b)$ 在右邊。

($\Leftarrow$) 設 $\langle ha,hb\rangle$ 給出 $ha:a\in A$、$hb:b\in B$，且 $hn:(a,b)\notin A\times C$。\
給出 $ha$ 與 $hb$。\
若 $b\in C$（此時記為 $hc$），則 $\langle ha,hc\rangle$ 證明 $(a,b)\in A\times C$（`hn ⟨ha, hc⟩`）。\
這與 $hn$ 矛盾，所以 $b\notin C$（`fun hc => hn ⟨ha, hc⟩`）。\
三個部分 $ha$、$hb$、$b\notin C$ 合起來，$(a,b)$ 在左邊。 ∎

```lean
example {α β : Type} (A : Set α) (B C : Set β) : A ×ˢ (B \ C) = (A ×ˢ B) \ (A ×ˢ C) := by
  ext ⟨a, b⟩
  simp only [Set.mem_prod, Set.mem_sdiff]
  constructor
  · intro ⟨ha, hb, hc⟩
    exact ⟨⟨ha, hb⟩, fun h => hc h.2⟩
  · intro ⟨⟨ha, hb⟩, hn⟩
    exact ⟨ha, hb, fun hc => hn ⟨ha, hc⟩⟩
```

---

## 6.1

**Claim.** zigzag 把 $0,1,2,3,4,5,6$ 依序映到 $0,1,-1,2,-2,3,-3$；$-3$ 是 $n=6$ 的像。

**Proof.**
依定義：$n$ 偶時 $\mathrm{zigzag}(n)=-(n/2)$，$n$ 奇時 $\mathrm{zigzag}(n)=n/2+1$，其中 $n/2$ 是自然數除法，去掉餘數。\

| $n$ | 奇偶 | $n/2$ | $\mathrm{zigzag}(n)$ |
|---|---|---|---|
| 0 | 偶 | 0 | $-0=0$ |
| 1 | 奇 | 0 | $0+1=1$ |
| 2 | 偶 | 1 | $-1$ |
| 3 | 奇 | 1 | $1+1=2$ |
| 4 | 偶 | 2 | $-2$ |
| 5 | 奇 | 2 | $2+1=3$ |
| 6 | 偶 | 3 | $-3$ |

所以被送到 $-3$ 的是 $n=6$。 ∎

---

## 6.2

**Claim.** zigzag 是從 $\mathbb N$ 到 $\mathbb Z$ 的雙射（bijection）。

**Proof.**
雙射 = 單射 + 滿射（`constructor` 分兩部分）。

單射：設 $a,b\in\mathbb N$ 且 $\mathrm{zigzag}(a)=\mathrm{zigzag}(b)$，記為 $h$。\
分成 $a,b$ 的奇偶共四種情形（`by_cases` 兩個 `by_cases`）：

- $a$ 偶、$b$ 偶：$h$ 是 $-(a/2)=-(b/2)$，所以 $a/2=b/2$；偶數滿足 $n=2\cdot(n/2)$，故 $a=b$。
- $a$ 奇、$b$ 奇：$h$ 是 $a/2+1=b/2+1$，所以 $a/2=b/2$；奇數滿足 $n=2\cdot(n/2)+1$，故 $a=b$。
- $a$ 偶、$b$ 奇：左邊 $-(a/2)\le0$，右邊 $b/2+1\ge1$，兩邊不可能相等，矛盾。
- $a$ 奇、$b$ 偶：左邊 $a/2+1\ge1$，右邊 $-(b/2)\le0$，兩邊不可能相等，矛盾。

Lean 裡 `simp [zigzag, ha, hb] at h` 依奇偶展開定義，再由 `omega` 做上述算術，一次處理四種情形。\
所以 $\mathrm{zigzag}(a)=\mathrm{zigzag}(b)$ 蕴含 $a=b$，單射得證。

滿射：任給 $z\in\mathbb Z$，要找 $n\in\mathbb N$ 使 $\mathrm{zigzag}(n)=z$。\
由 `Int.eq_nat_or_neg z`，存在 $k\in\mathbb N$ 使 $z=k$ 或 $z=-k$。分兩種情形：

- $z=k$：
  - 若 $k=0$，則 $z=0$；取原像 $n=0$，$\mathrm{zigzag}(0)=0=z$。
  - 若 $k>0$，則 $z=k\ge1$；取原像 $n=2k-1$。此時 $(2k-1)\%2=1$，是奇數，走奇數那支：$\mathrm{zigzag}(2k-1)=(2k-1)/2+1=(k-1)+1=k=z$。
- $z=-k$：取原像 $n=2k$。此時 $(2k)\%2=0$，是偶數，走偶數那支：$\mathrm{zigzag}(2k)=-(2k/2)=-k=z$。

每個 $z$ 都有原像，滿射得證。單射 + 滿射，所以 zigzag 是雙射。 ∎

```lean
def zigzag (n : ℕ) : ℤ :=
  if n % 2 = 0
    then -(n / 2 : ℤ)
  else
    n / 2 + 1

example : Function.Bijective zigzag := by
  constructor
  · intro a b h
    by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;> simp [zigzag, ha, hb] at h <;> omega
  · intro z
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg z
    · by_cases hk0 : k = 0
      · use 0
        simp [zigzag, hk, hk0]
      · use 2 * k - 1
        have h1 : (2 * k - 1) % 2 = 1 := by omega
        simp [zigzag, h1, hk]
        omega
    · use 2 * k
      simp [zigzag, hk]
```

---

## 6.3

**Claim.** $\mathrm{unzigzag}$ 的公式分兩種情形：

$$
\mathrm{unzigzag}(z)=
\begin{cases}
2z-1, & z\ge1,\\
-2z, & z\le0.
\end{cases}
$$

且對每個 $n\in\mathbb N$，$\mathrm{unzigzag}(\mathrm{zigzag}(n))=n$。

**Proof.**
先寫公式：Lean 的定義是「若 $1\le z$，取 $(2z-1).\mathrm{toNat}$；否則取 $(-2z).\mathrm{toNat}$」。\
「否則」即 $\neg(1\le z)$，等價於 $z\le0$。\
在 $z\ge1$ 時 $2z-1\ge0$，在 $z\le0$ 時 $-2z\ge0$，所以 `.toNat` 只是把這個非負整數看成對應的自然數，公式如上。

再證 $\mathrm{unzigzag}(\mathrm{zigzag}(n))=n$：分成 $n$ 的奇偶兩種情形。\
用到 $n=2\cdot(n/2)+n\%2$，且 $n\%2$ 只能是 $0$ 或 $1$。

- $n$ 偶（$n\%2=0$）：$\mathrm{zigzag}(n)=-(n/2)\le0$，所以 $\mathrm{zigzag}(n)$ 落在 $z\le0$ 那一支。\
  於是 $\mathrm{unzigzag}(\mathrm{zigzag}(n))=-2\cdot(-(n/2))=2\cdot(n/2)$。\
  $n$ 偶時 $n=2\cdot(n/2)+0=2\cdot(n/2)$，所以結果是 $n$。

- $n$ 奇（$n\%2=1$）：$\mathrm{zigzag}(n)=n/2+1\ge1$，所以 $\mathrm{zigzag}(n)$ 落在 $z\ge1$ 那一支。\
  於是 $\mathrm{unzigzag}(\mathrm{zigzag}(n))=2\cdot(n/2+1)-1=2\cdot(n/2)+1$。\
  $n$ 奇時 $n=2\cdot(n/2)+1$，所以結果是 $n$。

兩種情形都得到 $n$，故 $\mathrm{unzigzag}(\mathrm{zigzag}(n))=n$ 對每個 $n\in\mathbb N$ 成立。 ∎

```lean
-- zigzag 的定義見 6.2 的區塊；這裡只加 unzigzag 的定義
def unzigzag (z : ℤ) : ℕ :=
  if 1 ≤ z
    then (2 * z - 1).toNat
  else
    (-2 * z).toNat

example (n : ℕ) : unzigzag (zigzag n) = n := by
  by_cases hn : n % 2 = 0
  · have hz : zigzag n = -(n / 2 : ℤ) := by simp [zigzag, hn]
    have h1 : ¬ (1 ≤ zigzag n) := by omega
    have h2 : unzigzag (zigzag n) = (-2 * zigzag n).toNat := by simp [unzigzag, h1]
    rw [h2, hz]
    simp
    omega
  · have hz : zigzag n = (n / 2 : ℤ) + 1 := by simp [zigzag, hn]
    have h1 : 1 ≤ zigzag n := by omega
    have h2 : unzigzag (zigzag n) = (2 * zigzag n - 1).toNat := by simp [unzigzag, h1]
    rw [h2, hz]
    simp
    omega
```
