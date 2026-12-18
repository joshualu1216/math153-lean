/-
Week 14: Checking conjectures with Lean. In-class Practice.

This file is for running and reading the Lean. The questions and the hand-in instructions are
in 11-Week-14-In-class-Practice.md; hand in one .md file as described there.
-/

import Mathlib

open Matrix

def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]
def B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 2]

/-- `W` is a subspace of `V`: it contains `0`, it is closed under addition,
and it is closed under multiplication by real numbers. -/
def IsSubspace {V : Type} [AddCommGroup V] [Module ℝ V] (W : Set V) : Prop :=
  (0 : V) ∈ W ∧
  (∀ x ∈ W, ∀ y ∈ W, x + y ∈ W) ∧
  (∀ c : ℝ, ∀ x ∈ W, c • x ∈ W)

/-! ## Exercise 1
Replace each `0` below with the number you computed by hand. -/

theorem ex1_AB : A * B = !![0, 0; 0, 0] := by
  sorry

theorem ex1_BA : B * A = !![0, 0; 0, 0] := by
  sorry

theorem ex1_trAB : trace (A * B) = 0 := by
  sorry

theorem ex1_detBA : det (B * A) = 0 := by
  sorry

/-! ## Exercise 2 -/

/-! ## Exercise 3 -/

/-! ## Exercise 4 -/
