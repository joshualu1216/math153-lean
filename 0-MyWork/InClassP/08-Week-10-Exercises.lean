/-
Week 10: Sets. Exercises.

This file is for running and reading the Lean. The questions and the hand-in instructions are
in 08-Week-10-In-class-Practice.md (Exercises 1, 3 and 5) and 08-Week-10-Homework.md
(Exercises 2, 4 and 6). Hand in one .md file per assignment, as those files describe.

Exercise 1 asks you to write Lean: replace the `sorry`s, then copy your Lean into your .md file.
Every other exercise gives you a complete Lean proof. Read it here, then write the proof in
words in your .md file.

To read a proof: put the cursor after each line and look at the Infoview. If you do not
understand what a `have` gives you, change `have h : … := …` to `have h := …` and look at `h`
in the Infoview. Use `#check name` for a lemma you do not know.

The handout examples are included, because Exercise 5 uses `cantor`.
-/

import Mathlib

/-! ## 1. A set is a proposition -/

-- Handout example: solving an equation is proving two sets equal.
example : {x : ℝ | x ^ 2 - 3 * x + 2 = 0} = {1, 2} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have h : (x - 1) * (x - 2) = 0 := by
      calc (x - 1) * (x - 2) = x ^ 2 - 3 * x + 2 := by ring
        _ = 0 := hx
    obtain h1 | h2 := mul_eq_zero.mp h
    · left
      exact sub_eq_zero.mp h1
    · right
      exact sub_eq_zero.mp h2
  · intro hx
    obtain h1 | h2 := hx
    · rw [h1]
      norm_num
    · rw [h2]
      norm_num

/-
Exercise 1 [In-class]. Write the proof in words, then replace the `sorry` with a Lean proof.
1.1  A ⊆ B if and only if A ∩ B = A.
1.2  The statement is the second `example` below.

`x ∈ A ∩ B` is `x ∈ A ∧ x ∈ B` (`Set.mem_inter_iff`).
To use `h : A ⊆ B`: from `hx : x ∈ A` you get `h hx : x ∈ B`.
`by_cases hA : x ∈ A` splits into the cases x ∈ A and x ∉ A.
-/
example {α : Type} (A B : Set α) : A ⊆ B ↔ A ∩ B = A := by
  constructor
  · intro h
    ext x
    constructor
    · intro hx
      exact hx.1
    · intro hx
      have hB : x ∈ B := h hx
      exact ⟨hx, hB⟩
  · intro h x hx
    have h' : x ∈ A ∩ B := by rw [h]; exact hx
    exact h'.2

example {α : Type} (A B C : Set α) (h1 : A ∩ B = A ∩ C) (h2 : A ∪ B = A ∪ C) : B = C := by
  ext x
  constructor
  · intro hB
    have h : x ∈ A ∪ C := by rw [← h2]; exact Or.inr hB
    by_cases hA : x ∈ A
    · have h' : x ∈ A ∩ C := by rw [← h1]; exact ⟨hA, hB⟩
      exact h'.2
    · have h' : x ∈ C := by
        rw [Set.mem_union] at h
        obtain hA | hC := h
        · contradiction
        · exact hC
      exact h'
  · intro hC
    have h : x ∈ A ∪ B := by rw [h2]; exact Or.inr hC
    by_cases hA : x ∈ A
    · have h' : x ∈ A ∩ B := by rw [h1]; exact ⟨hA, hC⟩
      exact h'.2
    · have h' : x ∈ B := by
        rw [Set.mem_union] at h
        obtain hA | hB := h
        · contradiction
        · exact hB
      exact h'

/-
Exercise 2 [Homework]. A ∩ B = A ∪ B if and only if A = B.
Read the proof and write it as a proof in words.
-/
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

/-! ## 2. Set operations -/

-- Handout example: De Morgan's law.
example {α : Type} (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff]
  constructor
  · intro h
    constructor
    · intro hA
      exact h (Or.inl hA)
    · intro hB
      exact h (Or.inr hB)
  · intro h hAB
    obtain hA | hB := hAB
    · exact h.1 hA
    · exact h.2 hB

/-
Exercise 3 [In-class]. The intersection of the intervals (-1/n, 1/n), n = 1, 2, 3, …, is {0}.
Read the proof and write it as a proof in words.

`ℕ+` is the positive integers 1, 2, 3, ….  `Set.Ioo a b` is the open interval (a, b).
`exists_nat_gt a : ∃ n : ℕ, a < n`: every real number is smaller than some natural number.
`↑↑i` in the Infoview: `i : ℕ+` viewed first as a natural number, then as a real number.
-/
example : ⋂ n : ℕ+, Set.Ioo (-(1 / n : ℝ)) (1 / n : ℝ) = {0} := by
  ext x
  simp only [Set.mem_iInter, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hx
    have hpos := abs_pos.mpr hx
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |x|)   -- some natural number n is larger than 1 / |x|
    have hn0 := by
      have hn1 := lt_trans (by positivity) hn
      exact_mod_cast hn1
    have h1 := abs_lt.mpr (h ⟨n, hn0⟩)
    have h3 := (one_div_lt hpos (by positivity)).mp hn
    exact lt_asymm h1 h3
  · intro hx n
    rw [hx]
    have hpos : 0 < 1 / (n : ℝ) := by positivity
    exact ⟨neg_neg_of_pos hpos, hpos⟩

/-
Exercise 4 [Homework]. Read the two proofs and write each as a proof in words.
4.1  De Morgan's law for infinitely many sets.
4.2  A × (B \ C) = (A × B) \ (A × C).
-/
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

example {α β : Type} (A : Set α) (B C : Set β) : A ×ˢ (B \ C) = (A ×ˢ B) \ (A ×ˢ C) := by
  ext ⟨a, b⟩
  simp only [Set.mem_prod, Set.mem_sdiff]
  constructor
  · intro ⟨ha, hb, hc⟩
    exact ⟨⟨ha, hb⟩, fun h => hc h.2⟩
  · intro ⟨⟨ha, hb⟩, hn⟩
    exact ⟨ha, hb, fun hc => hn ⟨ha, hc⟩⟩

/-! ## 3. Power sets and countability -/

-- Handout example: Cantor's theorem. Exercise 5 uses it.
theorem cantor {X : Type} (f : X → Set X) : ¬ Function.Surjective f := by
  intro hf
  let S : Set X := {x | x ∉ f x}
  obtain ⟨x₀, hx₀⟩ := hf S
  by_cases h : x₀ ∈ S
  · have h' : x₀ ∉ f x₀ := h
    rw [hx₀] at h'
    exact h' h
  · have h' : x₀ ∈ f x₀ := by
      by_contra h''
      exact h h''
    rw [hx₀] at h'
    exact h h'

/-
Exercise 5 [In-class]. A definition, two statements with their proofs, and a hint for 5.3.
See 08-Week-10-In-class-Practice.md for 5.1–5.3.

`open Classical` and `noncomputable` only let us write `if n ∈ A then … else …`; ignore them.
`congrFun : f = g → ∀ x, f x = g x`: equal functions are equal at every point.
`a <;> b`: run `b` on every case that `a` produces.
-/
open Classical in
noncomputable
def χ (A : Set ℕ) : ℕ → ℕ :=
  fun n => if n ∈ A then 1 else 0

example : Function.Injective (χ : (Set ℕ) → (ℕ → ℕ)) := by
  intro A B h
  ext n
  have hn := congrFun h n
  by_cases hA : n ∈ A <;> by_cases hB : n ∈ B <;> simp [χ, hA, hB] at hn ⊢

example (g : ℕ → ℕ) (hg : ∀ n, g n = 0 ∨ g n = 1) : ∃ A : Set ℕ, χ A = g := by
  use {n | g n = 1}
  funext n
  obtain h | h := hg n
  · simp [χ, h]
  · simp [χ, h]

-- Hint for 5.3.
example : ¬ ∃ F : ℕ → (ℕ → ℕ), ∀ g : ℕ → ℕ, (∀ n, g n = 0 ∨ g n = 1) → ∃ m, F m = g := by
  intro ⟨F, hF⟩
  let f : ℕ → Set ℕ := fun m => {n | F m n = 1}
  apply cantor f
  intro A
  have h01 : ∀ n, χ A n = 0 ∨ χ A n = 1 := by
    intro n
    by_cases hA : n ∈ A <;> simp [χ, hA]
  obtain ⟨m, hm⟩ := hF (χ A) h01
  use m
  ext n
  have h := congrFun hm n
  by_cases hA : n ∈ A <;> simp [f, χ, hA, h]

/-
Exercise 6 [Homework]. zigzag is a bijection from ℕ to ℤ, and unzigzag is its inverse.
See 08-Week-10-Homework.md for 6.1–6.3. Use `#eval` to compute values.

`n / 2` drops the remainder: 7 / 2 = 3.  `n % 2` is the remainder after dividing by 2.
`Int.eq_nat_or_neg z : ∃ k : ℕ, z = k ∨ z = -k`.
`omega` does the arithmetic with + and - and inequalities on ℕ and ℤ.
`z.toNat` turns an integer z ≥ 0 into the same natural number.
-/
def zigzag (n : ℕ) : ℤ :=
  if n % 2 = 0
    then -(n / 2 : ℤ)
  else
    n / 2 + 1

#eval zigzag 0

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

def unzigzag (z : ℤ) : ℕ :=
  if 1 ≤ z
    then (2 * z - 1).toNat
  else
    (-2 * z).toNat

#eval unzigzag (zigzag 0)
