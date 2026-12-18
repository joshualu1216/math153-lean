---
module: 9
title: Week 11 In-class Practice
week: 11
audience: students
---

# Week 11 In-class Practice

The exercises we do in class: Exercise 1, Exercise 3 and Exercise 5. The rest are in the [Week 11 Homework](09-Week-11-Homework.md). Each exercise names the section of the [Week 11 Student Handout](09-Week-11-Student-Handout.md) it practises. The Lean for all three exercises is in `09-Week-11-In-class-Practice.lean`.

Exercise 1 asks for a proof in words and Lean. Exercises 3 and 5 give you the Lean; you write the proofs in words. Proofs in words may be in Chinese or English; write them one step per line.

Hand in one `.md` file. Label each answer with its number (`1.1`, `3.2`, `5.3`, and so on). Put your Lean code in a code block that starts with ` ```lean `.

---

## Exercise 1: Symmetric and transitive

*Handout section: 1. Relations and their four properties*

Only the statement is given, in Lean.

**1.1** Write the statement as one mathematical sentence, without Lean notation.

**1.2** Write the proof in words, then replace the `sorry` with a Lean proof.

**1.3** On the set $\{1,2\}$, give a relation that is symmetric and transitive but not reflexive (list its pairs), and say which hypothesis of the statement it fails.

- To use a "for all" hypothesis: `hsymm x y hxy : r y x` (with `hxy : r x y`); `htrans x y z h1 h2 : r x z`.
- To use a "there exists" hypothesis: `obtain ⟨y, hxy⟩ := hex x`.

```lean
example {α : Type} (r : α → α → Prop)
    (hsymm : ∀ x y, r x y → r y x)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    (hex : ∀ x, ∃ y, r x y) :
    ∀ x, r x x := by
  sorry
```

---

## Exercise 3: The classes form a partition

*Handout section: 2. Equivalence relations and classes*

Let $\sim$ be an equivalence relation. Read the two proofs below and write each as a proof in words. The definition `cls` and the theorem `cls_eq_iff` are from the handout.

**3.1** Any two classes are equal or disjoint: for all $a$ and $b$, $[a]=[b]$ or $[a]\cap[b]=\varnothing$.

**3.2** Every element belongs to some class.

- `(cls_eq_iff h a b).mpr` is the ($\Leftarrow$) direction of the handout example: it turns `r a b` into `cls r a = cls r b`.
- `by_cases hab : r a b` splits into the cases $a\sim b$ and "$a\sim b$ does not hold".
- `Set.eq_empty_iff_forall_notMem : S = ∅ ↔ ∀ x, x ∉ S`: to prove a set is empty, prove that no element belongs to it.

```lean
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

*Handout section: 3. Partial orders and total orders*

Let $\le$ be a partial order and $S$ a set.

- $a$ is an **upper bound** of $S$: every $x\in S$ has $x\le a$.
- $a$ is a **least upper bound** (sup) of $S$: $a$ is an upper bound of $S$, and $a\le$ every upper bound.
- The sup need not be in $S$: $\{x\in\mathbb R\mid x<1\}$ has sup 1, and 1 is not in the set.

Read the three proofs below and write each as a proof in words.

**5.1** A sup, if it exists, is unique.

**5.2** If $a\in S$ and $a$ is an upper bound of $S$, then $a$ is the sup of $S$.

**5.3** If $S\subseteq T$, $a$ is the sup of $S$ and $b$ is the sup of $T$, then $a\le b$.

- `ha : LeastUpper S a` is an "and": `ha.1 : UpperBound S a`, and `ha.2 b hb : a ≤ b` for every upper bound `hb : UpperBound S b`.
- `hub x hx : x ≤ a` for `hub : UpperBound S a`. `le_antisymm : a ≤ b → b ≤ a → a = b`.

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
