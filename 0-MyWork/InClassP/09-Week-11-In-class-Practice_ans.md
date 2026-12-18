# Week 11 In-class Practice

## Exercise 1: Symmetric and transitive

**1.1**

若一個集合上的關係是對稱且傳遞的，且每個元素都與至少一個元素有此關係，則每個元素都與自己有此關係。

**1.2**

**Claim.** 對稱且傳遞、且每個元素都與至少一個元素有此關係的關係，必定是自反的。

**Proof.**
任取 $x$。
由「每個元素都與至少一個元素有此關係」的假設，取 $y$ 使 $x\,R\,y$。
由對稱性，得 $y\,R\,x$。
由傳遞性，由 $x\,R\,y$ 與 $y\,R\,x$ 得 $x\,R\,x$。
所以每個 $x$ 都滿足 $x\,R\,x$，即此關係是自反的。 ∎

```lean
example {α : Type} (r : α → α → Prop)
    (hsymm : ∀ x y, r x y → r y x)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    (hex : ∀ x, ∃ y, r x y) :
    ∀ x, r x x := by
  intro x
  obtain ⟨y, hxy⟩ := hex x
  have hyx : r y x := hsymm x y hxy
  exact htrans x y x hxy hyx
```

**1.3**

在 $\{1,2\}$ 上取關係 $R=\{(1,1)\}$，即只有一對：$1\,R\,1$。

- 對稱：唯一的配對是 $1\,R\,1$，反向寫法仍是 $1\,R\,1$，所以對稱。
- 傳遞：唯一可能的鏈是 $1\,R\,1$ 且 $1\,R\,1$，結論 $1\,R\,1$ 成立，所以傳遞。
- 不自反：$2\,R\,2$ 不成立，所以不是自反的。

它不滿足證明的第三個假設「每個元素都與至少一個元素有此關係」：取 $x=2$ 來看，不存在任何 $y$ 使 $2\,R\,y$。這正是 1.2 的證明中用到、並且不可或缺的一步。

---

## Exercise 3: The classes form a partition

設 $\sim$ 是等價關係，$[a]=\{x\mid x\sim a\}$。

**3.1**

**Claim.** 對任意 $a,b$，$[a]=[b]$ 或 $[a]\cap[b]=\varnothing$。

**Proof.**
任取 $a$ 與 $b$，分兩種情況。

情況一：$a\sim b$。
由講義的定理「$\sim$ 是等價關係時 $[a]=[b]\iff a\sim b$」的 $(\Leftarrow)$ 方向，得 $[a]=[b]$。

情況二：$a\sim b$ 不成立。
要證 $[a]\cap[b]=\varnothing$，只需證沒有任何 $x$ 同時在 $[a]$ 與 $[b]$ 中。
設 $x\in[a]\cap[b]$，則 $x\sim a$ 且 $x\sim b$。
由對稱性，由 $x\sim a$ 得 $a\sim x$。
由傳遞性，由 $a\sim x$ 與 $x\sim b$ 得 $a\sim b$，與本情況的假設矛盾。
所以 $[a]\cap[b]$ 中沒有元素，即 $[a]\cap[b]=\varnothing$。

兩種情況都得到「$[a]=[b]$ 或 $[a]\cap[b]=\varnothing$」。 ∎

**3.2**

**Claim.** 每個元素都屬於某個等價類。

**Proof.**
任取 $x$。
取 $a=x$，要證 $x\in[x]$，也就是 $x\sim x$。
這由 $\sim$ 的自反性得到。
所以 $x$ 屬於 $[x]$ 這個類。 ∎

```lean
def cls {α : Type} (r : α → α → Prop) (a : α) : Set α := {x | r x a}

theorem cls_eq_iff {α : Type} {r : α → α → Prop} (h : Equivalence r) (a b : α) :
    cls r a = cls r b ↔ r a b := by
  constructor
  · intro hab
    have ha : a ∈ cls r a := h.refl a
    rw [hab] at ha
    exact ha
  · intro hab
    ext x
    constructor
    · intro hx
      exact h.trans hx hab
    · intro hx
      exact h.trans hx (h.symm hab)

example {α : Type} {r : α → α → Prop} (h : Equivalence r) :
    ∀ a b, cls r a = cls r b ∨ cls r a ∩ cls r b = ∅ := by
  intro a b
  by_cases hab : r a b
  · left
    exact (cls_eq_iff h a b).mpr hab
  · right
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hax := h.symm hx.1
    have hab' := h.trans hax hx.2
    exact hab hab'

example {α : Type} {r : α → α → Prop} (h : Equivalence r) : ∀ x, ∃ a, x ∈ cls r a := by
  intro x
  exact ⟨x, h.refl x⟩
```

---

## Exercise 5: The least upper bound

設 $\le$ 是偏序，$S$ 是集合。$a$ 是 $S$ 的上界表示每個 $x\in S$ 都有 $x\le a$；$a$ 是 $S$ 的最小上界（sup）表示 $a$ 是上界，且 $a\le$ 每個上界。

**5.1**

**Claim.** $S$ 的 sup 若存在，則唯一。

**Proof.**
設 $a$ 與 $b$ 都是 $S$ 的 sup。
因為 $a$ 是 sup：$a$ 小於或等於每個上界。
而 $b$ 是上界（因為 $b$ 是 sup 的一部分），所以 $a\le b$。
同理，因為 $b$ 是 sup 且 $a$ 是上界，所以 $b\le a$。
由偏序的反對稱性，由 $a\le b$ 與 $b\le a$ 得 $a=b$。 ∎

**5.2**

**Claim.** 若 $a\in S$ 且 $a$ 是 $S$ 的上界，則 $a$ 是 $S$ 的 sup。

**Proof.**
要證 $a$ 是 sup，需證兩件事。
第一件：$a$ 是上界——這就是假設。
第二件：$a\le$ 每個上界。
設 $b$ 是 $S$ 的上界。
因為 $a\in S$，把 $b$ 的上界性用在元素 $a$ 上，得 $a\le b$。
所以 $a$ 是 $S$ 的最小上界。 ∎

**5.3**

**Claim.** 若 $S\subseteq T$、$a$ 是 $S$ 的 sup、$b$ 是 $T$ 的 sup，則 $a\le b$。

**Proof.**
要證 $a\le b$：因為 $a$ 是 $S$ 的 sup，只要先證 $b$ 是 $S$ 的上界，再用 $a$ 是最小的，就得到 $a\le b$。
證 $b$ 是 $S$ 的上界：任取 $x\in S$。
因為 $S\subseteq T$，得 $x\in T$。
因為 $b$ 是 $T$ 的上界，由 $x\in T$ 得 $x\le b$。
所以 $b$ 是 $S$ 的上界，於是 $a\le b$。 ∎

```lean
def UpperBound {α : Type} [PartialOrder α] (S : Set α) (a : α) : Prop := ∀ x ∈ S, x ≤ a
def LeastUpper {α : Type} [PartialOrder α] (S : Set α) (a : α) : Prop :=
  UpperBound S a ∧ ∀ b, UpperBound S b → a ≤ b

example {α : Type} [PartialOrder α] (S : Set α) (a b : α)
    (ha : LeastUpper S a) (hb : LeastUpper S b) : a = b := by
  have hab := ha.2 b hb.1
  have hba := hb.2 a ha.1
  exact le_antisymm hab hba

example {α : Type} [PartialOrder α] (S : Set α) (a : α)
    (haS : a ∈ S) (hub : UpperBound S a) : LeastUpper S a := by
  simp [LeastUpper, UpperBound] at *
  constructor
  . exact hub
  . intro b h
    exact h a haS

example {α : Type} [PartialOrder α] (S T : Set α) (a b : α) (hST : S ⊆ T)
    (ha : LeastUpper S a) (hb : LeastUpper T b) : a ≤ b := by
  apply ha.2 b
  intro x hx
  exact hb.1 x (hST hx)
```
