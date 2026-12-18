/-
Week 11: Relations. Homework (Exercises 2, 4 and 6).

This file is for running and reading the Lean. The questions and the hand-in instructions are
in 09-Week-11-Homework.md; hand in one .md file as described there.

Exercise 4.1 asks you to write Lean: replace the `sorry`s, then copy your Lean into your .md
file. Every other exercise gives you a complete Lean proof. Read it here, then write the proof
in words in your .md file.

To read a proof: put the cursor after each line and look at the Infoview. If you do not
understand what a `have` gives you, change `have h : … := …` to `have h := …` and look at `h`
in the Infoview. Use `#check name` for a lemma you do not know.

The definitions `cls`, `UpperBound` and `LeastUpper` and the theorem `cls_eq_iff` from the
handout and the In-class Practice are repeated here, so that this file runs on its own.
-/

import Mathlib

/-! ## 1. Relations and their four properties -/

/-
Exercise 2. A relation is reflexive, symmetric and transitive (an "equivalence
relation", Section 2 of the handout) exactly when it is reflexive and *circular*: x R y and y R z give z R x.
Read the proof and write it as a proof in words.

`hsymm x z hxz : r z x`;  `hcirc x x y (hrefl x) hxy : r y x`.
-/
example {α : Type} (r : α → α → Prop) :
    ((∀ x, r x x) ∧ (∀ x y, r x y → r y x) ∧ (∀ x y z, r x y → r y z → r x z)) ↔
    ((∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r z x)) := by
  constructor
  · intro ⟨hrefl, hsymm, htrans⟩
    constructor
    · exact hrefl
    · intro x y z hxy hyz
      have hxz := htrans x y z hxy hyz
      exact hsymm x z hxz
  · intro ⟨hrefl, hcirc⟩
    have hsymm : ∀ x y, r x y → r y x := by
      intro x y hxy
      exact hcirc x x y (hrefl x) hxy
    constructor
    · exact hrefl
    constructor
    · exact hsymm
    · intro x y z hxy hyz
      have hzx := hcirc x y z hxy hyz
      exact hsymm z x hzx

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
Exercise 4. Let f : A → B, and define a ∼ b to mean f a = f b. In Lean this
relation is `SameImage f`.
4.1  Prove that ∼ is an equivalence relation. Proof in words, then replace the three `sorry`s.
4.2  Prove that [a] = f⁻¹({f a}): the classes are the preimages. Read the proof and write it
     as a proof in words.
4.3  Every equivalence relation arises this way: if ∼ is an equivalence relation and
     f a = [a], then a ∼ b ↔ f a = f b. Proof in words only.

`constructor` splits `Equivalence` into three goals: reflexive, symmetric, transitive.
Facts about equality: `rfl : a = a`; `h.symm : b = a` for `h : a = b`;
`h1.trans h2 : a = c` for `h1 : a = b` and `h2 : b = c`.
`x ∈ f ⁻¹' S` means `f x ∈ S` (`Set.mem_preimage`); `y ∈ {c}` means `y = c`
(`Set.mem_singleton_iff`).
-/
def SameImage {α β : Type} (f : α → β) (a b : α) : Prop := f a = f b

example {α β : Type} (f : α → β) : Equivalence (SameImage f) := by
  constructor
  · sorry
  · sorry
  · sorry

example {α β : Type} (f : α → β) (a : α) : cls (SameImage f) a = f ⁻¹' {f a} := by
  ext x
  constructor
  . intro h
    simp [cls, SameImage] at h
    simp [Set.mem_preimage]
    exact h
  . intro h
    simp [Set.mem_preimage] at h
    simp [cls, SameImage]
    exact h

/-! ## 3. Partial orders and total orders -/

/-
A partial order is reflexive, antisymmetric and transitive. A total order is a partial order
in which any two elements are comparable: a ≤ b or b ≤ a.
`[PartialOrder α]`: `≤` on `α` is a partial order.  `[LinearOrder α]`: `≤` is a total order.
`le_antisymm : a ≤ b → b ≤ a → a = b`.  `le_total a b : a ≤ b ∨ b ≤ a` (total orders only).
On `Set α`, `≤` is `⊆`.
-/

-- From the In-class Practice, Exercise 5: upper bound and least upper bound (sup).
def UpperBound {α : Type} [PartialOrder α] (S : Set α) (a : α) : Prop := ∀ x ∈ S, x ≤ a
def LeastUpper {α : Type} [PartialOrder α] (S : Set α) (a : α) : Prop :=
  UpperBound S a ∧ ∀ b, UpperBound S b → a ≤ b

/-
Exercise 6. The sup of a two-element set. Read the two proofs and write each as a
proof in words.
6.1  In a total order, {a, b} has a sup, and it is a or b.
6.2  Under ⊆, the sup of {A, B} is A ∪ B. So in a partial order the sup of two elements need
     not be one of them.

`le_total a b : a ≤ b ∨ b ≤ a` (total orders only).  `le_of_eq : a = b → a ≤ b`.
`x ∈ {a, b}` means `x = a ∨ x = b` (`Set.mem_insert_iff`, `Set.mem_singleton_iff`).
`Set.subset_union_left : A ⊆ A ∪ B`, `Set.subset_union_right : B ⊆ A ∪ B`,
`Set.union_subset : A ⊆ C → B ⊆ C → A ∪ B ⊆ C`.
-/
example {α : Type} [LinearOrder α] (a b : α) : LeastUpper {a, b} a ∨ LeastUpper {a, b} b := by
  obtain h | h := le_total a b
  · right
    constructor
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      obtain hxa | hxb := hx
      · rw [hxa]
        exact h
      · exact le_of_eq hxb
    · intro c hc
      exact hc b (by simp)
  · left
    constructor
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      obtain hxa | hxb := hx
      · exact le_of_eq hxa
      · rw [hxb]
        exact h
    · intro c hc
      exact hc a (by simp)

example {α : Type} (A B : Set α) : LeastUpper ({A, B} : Set (Set α)) (A ∪ B) := by
  constructor
  · intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    obtain hXA | hXB := hX
    · rw [hXA]
      exact Set.subset_union_left
    · rw [hXB]
      exact Set.subset_union_right
  · intro C hC
    exact Set.union_subset (hC A (by simp)) (hC B (by simp))
