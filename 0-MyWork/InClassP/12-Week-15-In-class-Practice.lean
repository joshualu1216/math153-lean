/-
Week 15: Reading calculus in Lean; sizes of infinite sets. In-class Practice.

This file is for reading the Lean. You do not write Lean this week. The questions and the
hand-in instructions are in 12-Week-15-In-class-Practice.md; hand in one .md file as described
there. The `sorry` in Exercise 3 is on purpose: the proof is long and is left out.
-/

import Mathlib

open Filter Topology MeasureTheory

/-! ## Exercise 1
Write each statement as one mathematical sentence. -/

-- 1.1 Limits
-- (1)
example (f g : ℝ → ℝ) (a L M : ℝ) (hf : Tendsto f (𝓝[≠] a) (𝓝 L))
    (hg : Tendsto g (𝓝[≠] a) (𝓝 M)) :
    Tendsto (fun x => f x + g x) (𝓝[≠] a) (𝓝 (L + M)) :=
  hf.add hg
-- (2)
example : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
-- (3)
example : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero

-- 1.2 Derivatives
-- (4)
example (f g : ℝ → ℝ) (a f' g' : ℝ) (hf : HasDerivAt f f' a) (hg : HasDerivAt g g' a) :
    HasDerivAt (fun x => f x * g x) (f' * g a + f a * g') a :=
  hf.mul hg
-- (5)
example (f g : ℝ → ℝ) (a f' g' : ℝ) (hf : HasDerivAt f f' a) (hg : HasDerivAt g g' (f a)) :
    HasDerivAt (fun x => g (f x)) (g' * f') a :=
  hg.comp a hf

-- 1.3 Theorems
-- (6)
example (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) :
    Set.Icc (f a) (f b) ⊆ f '' Set.Icc a b :=
  intermediate_value_Icc hab hf
-- (7)
example (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ c ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f x ≤ f c :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hf
-- (8)
example (f : ℝ → ℝ) (a b : ℝ) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hf' : DifferentiableOn ℝ f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b, deriv f c = (f b - f a) / (b - a) :=
  exists_deriv_eq_slope f hab hf hf'

-- 1.4 Integrals
-- (9)
example (f : ℝ → ℝ) (a b : ℝ) (hf : Continuous f) :
    deriv (fun x => ∫ t in a..x, f t) b = f b :=
  Continuous.deriv_integral f hf a b
-- (10)
example (F f : ℝ → ℝ) (a b : ℝ) (hF : ∀ x ∈ Set.uIcc a b, HasDerivAt F (f x) x)
    (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, f x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hF hf

/-! ## The Schröder–Bernstein theorem (from the Handout's example) -/

theorem schroeder_bernstein {A B : Type} (f : A → B) (g : B → A)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ h : A → B, Function.Bijective h :=
  Function.Embedding.schroeder_bernstein hf hg

/-! ## Exercise 2: ℚ and ℕ have the same size -/

example : ∃ h : ℚ → ℕ, Function.Bijective h := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ℚ
  exact schroeder_bernstein f (fun n : ℕ => (n : ℚ)) hf Nat.cast_injective

/-! ## Exercise 3: a countable union of countable sets
`Set.range f = A n` says: `f` is a surjection from ℕ onto `A n`. -/

theorem union_of_countable {α : Type} (A : ℕ → Set α)
    (h : ∀ n, ∃ f : ℕ → α, Set.range f = A n) :
    ∃ g : ℕ → α, Set.range g = ⋃ n, A n := by
  sorry -- the proof is long and is left out here

/-! ## Exercise 4: ℝ is uncountable -/

example : ¬ ∃ f : ℕ → ℝ, Function.Surjective f := by
  rintro ⟨f, hf⟩
  exact Cardinal.not_countable_real (hf.range_eq ▸ Set.countable_range f)
