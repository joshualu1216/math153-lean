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
Hand computation: AB = [[2,1],[4,3]], BA = [[3,4],[1,2]], tr(AB) = 2 + 3 = 5, det(BA) = 3·2 - 4·1 = 2. -/

theorem ex1_AB : A * B = !![2, 1; 4, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]

theorem ex1_BA : B * A = !![3, 4; 1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]

theorem ex1_trAB : trace (A * B) = 5 := by
  rw [ex1_AB]
  simp [Matrix.trace, Fin.sum_univ_two]
  norm_num

theorem ex1_detBA : det (B * A) = 2 := by
  rw [ex1_BA, Matrix.det_fin_two_of]
  norm_num

#print axioms ex1_AB
#print axioms ex1_BA
#print axioms ex1_trAB
#print axioms ex1_detBA

/-! ## Exercise 2
Hand computation: M^2 = [[1,3],[0,4]], M^3 = [[1,7],[0,8]], M^4 = [[1,15],[0,16]].
Guess: M^n = [[1, 2^n - 1], [0, 2^n]]. -/

theorem ex2_Mpow : ∀ n : ℕ, M ^ n = !![1, 2 ^ n - 1; 0, 2 ^ n] := by
  intro n
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

#print axioms ex2_Mpow

/-! ## Exercise 3 -/

-- 3.1 True.
theorem ex3_1 : ∀ C : Matrix (Fin 2) (Fin 2) ℝ,
    IsSubspace {X : Matrix (Fin 2) (Fin 2) ℝ | X * C = C * X} := by
  intro C
  refine ⟨?_, ?_, ?_⟩
  · simp
  · intro x hx y hy
    simp only [Set.mem_ofPred_eq] at *
    rw [add_mul, mul_add, hx, hy]
  · intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_mul_assoc, mul_smul_comm, hx]

-- 3.2 False: the matrix 1 is in W₂, but 1 + 1 = 2 • 1 is not.
theorem ex3_2 : ¬ IsSubspace {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = X} := by
  intro h
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = X} := by
    simp
  have h2 := h.2.1 1 h1 1 h1
  simp only [Set.mem_ofPred_eq] at h2
  have h3 := congrFun (congrFun h2 0) 0
  simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two] at h3

#print axioms ex3_1
#print axioms ex3_2

/-! ## Exercise 4 -/

-- 4.1 True.
theorem ex4_1 : ∀ (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℝ), trace (X * Y) = trace (Y * X) := by
  intro n X Y
  exact Matrix.trace_mul_comm X Y

-- 4.2 False: X = !![0, 1; 0, 0], Y = !![1, 0; 0, 0] gives XY = 0 but YX = !![0, 1; 0, 0] ≠ 0.
theorem ex4_2 : ¬ ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y = 0 → Y * X = 0 := by
  intro h
  have h1 := h !![0, 1; 0, 0] !![1, 0; 0, 0] (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have h2 := congrFun (congrFun h1 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h2

#print axioms ex4_1
#print axioms ex4_2
