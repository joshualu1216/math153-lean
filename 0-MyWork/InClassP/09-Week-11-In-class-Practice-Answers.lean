/-
Week 11: Relations. In-class Practice (Exercises 1, 3 and 5) — Lean solutions.

This is the Lean solution version, separated into its own file. The questions are in
09-Week-11-In-class-Practice.md, and the hand-in file (proofs in words plus Lean code blocks)
is 09-Week-11-In-class-Practice_ans.md.

The `sorry` in Exercise 1 has been replaced with a proof below; Exercises 3 and 5 keep the
complete Lean proofs given in the handout/under the exercises. Everything else is unchanged
from 09-Week-11-In-class-Practice.lean, so this file compiles on its own.

To read a proof: put the cursor after each line and look at the Infoview. If you do not
understand what a `have` gives you, change `have h : … := …` to `have h := …` and look at `h`
in the Infoview. Use `#check name` for a lemma you do not know.

The handout examples are included, because Exercise 3 uses `cls` and `cls_eq_iff`.
-/

import Mathlib

/-! ## 1. Relations and their four properties -/

-- Handout example: divisibility on ℕ is reflexive, antisymmetric and transitive, not symmetric.
example : ∀ a : ℕ, a ∣ a := by
  intro a
  exact dvd_refl a

example : ∀ a b : ℕ, a ∣ b → b ∣ a → a = b := by
  intro a b hab hba
  exact Nat.dvd_antisymm hab hba

example : ∀ a b c : ℕ, a ∣ b → b ∣ c → a ∣ c := by
  intro a b c hab hbc
  obtain ⟨k, hk⟩ := hab
  obtain ⟨l, hl⟩ := hbc
  use k * l
  rw [hl, hk]
  ring

example : ¬ ∀ a b : ℕ, a ∣ b → b ∣ a := by
  intro h
  have h21 := h 1 2 (one_dvd 2)
  norm_num at h21

/-
Exercise 1. Only the statement is given, in Lean.
1.1  Write the statement as one mathematical sentence, without Lean notation.
1.2  Write the proof in words, then replace the `sorry` with a Lean proof.
1.3  On the set {1, 2}, give a relation that is symmetric and transitive but not reflexive
     (list its pairs), and say which hypothesis of the statement it fails.

To use a "for all" hypothesis: `hsymm x y hxy : r y x` (with `hxy : r x y`);
`htrans x y z h1 h2 : r x z`.  To use a "there exists" hypothesis: `obtain ⟨y, hxy⟩ := hex x`.
-/
example {α : Type} (r : α → α → Prop)
    (hsymm : ∀ x y, r x y → r y x)
    (htrans : ∀ x y z, r x y → r y z → r x z)
    (hex : ∀ x, ∃ y, r x y) :
    ∀ x, r x x := by
  intro x
  obtain ⟨y, hxy⟩ := hex x
  have hyx : r y x := hsymm x y hxy
  exact htrans x y x hxy hyx

/-! ## 2. Equivalence relations and classes -/

-- The equivalence class [a] = {x | x ∼ a}.
def cls {α : Type} (r : α → α → Prop) (a : α) : Set α := {x | r x a}

-- Handout example: [a] = [b] if and only if a ∼ b.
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

/-
Exercise 3. Let ∼ be an equivalence relation. Read the two proofs and write each
as a proof in words.
3.1  Any two classes are equal or disjoint: for all a and b, [a] = [b] or [a] ∩ [b] = ∅.
3.2  Every element belongs to some class.

`(cls_eq_iff h a b).mpr` is the (⇐) direction of the example: it turns `r a b` into
`cls r a = cls r b`.
`by_cases hab : r a b` splits into the cases a ∼ b and not a ∼ b.
`Set.eq_empty_iff_forall_notMem : S = ∅ ↔ ∀ x, x ∉ S`.
-/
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

/-! ## 3. Partial orders and total orders -/

/-
A partial order is reflexive, antisymmetric and transitive. A total order is a partial order
in which any two elements are comparable: a ≤ b or b ≤ a.
`[PartialOrder α]`: `≤` on `α` is a partial order.  `[LinearOrder α]`: `≤` is a total order.
`le_antisymm : a ≤ b → b ≤ a → a = b`.  `le_total a b : a ≤ b ∨ b ≤ a` (total orders only).
On `Set α`, `≤` is `⊆`.
-/

-- Handout example: {0} and {1} are not comparable under ⊆.
example : ¬ ({0} : Set ℕ) ⊆ {1} := by
  intro h
  have h0 := h (Set.mem_singleton 0)
  simp at h0

example : ¬ ({1} : Set ℕ) ⊆ {0} := by
  intro h
  have h1 := h (Set.mem_singleton 1)
  simp at h1

/-
Exercise 5. Let ≤ be a partial order and S a set.
- a is an upper bound of S: every x ∈ S has x ≤ a.
- a is a least upper bound (sup) of S: a is an upper bound of S, and a ≤ every upper bound.
The sup need not be in S: {x ∈ ℝ | x < 1} has sup 1, and 1 is not in the set.
Read the three proofs and write each as a proof in words.
5.1  A sup, if it exists, is unique.
5.2  If a ∈ S and a is an upper bound of S, then a is the sup of S.
5.3  If S ⊆ T, a is the sup of S and b is the sup of T, then a ≤ b.

`ha : LeastUpper S a` is an "and": `ha.1 : UpperBound S a`, and `ha.2 b hb : a ≤ b`
for every upper bound `hb : UpperBound S b`.  `hub x hx : x ≤ a` for `hub : UpperBound S a`.
`le_antisymm : a ≤ b → b ≤ a → a = b`.
-/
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
