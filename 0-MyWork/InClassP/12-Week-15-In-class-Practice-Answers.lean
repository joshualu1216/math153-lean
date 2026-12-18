/-
Week 15 In-class Practice: 用 Lean 核對 .md 答案中的計算（不是要交的檔案）。
-/

import Mathlib

/-! ### Exercise 2.1 : c(b(a(-6/8))) = 576 -/

-- a: 最簡分數 p/r
example : ((-6 : ℚ) / 8).num = -3 ∧ ((-6 : ℚ) / 8).den = 4 := by
  constructor <;> norm_num [Rat.num_div_eq_of_coprime, Rat.divInt_eq_div]

-- u(z) = 2z-1 (z ≥ 1), -2z (z ≤ 0)
def u (z : ℤ) : ℤ := if z ≥ 1 then 2 * z - 1 else -2 * z

example : u (-3) = 6 := by decide

-- c(m,n) = 2^m (2n+1)
def c (m n : ℕ) : ℕ := 2 ^ m * (2 * n + 1)

example : c 6 4 = 576 := by decide

/-! ### Exercise 2.2 : c m n = 1 → n = 0 (but r ≥ 1) -/

example (m n : ℕ) (h : c m n = 1) : n = 0 := by
  unfold c at h
  have h1 : 2 ^ m ≥ 1 := Nat.one_le_two_pow
  nlinarith

example (m n : ℕ) (hn : 1 ≤ n) : c m n ≠ 1 := by
  intro h
  unfold c at h
  have h1 : 2 ^ m ≥ 1 := Nat.one_le_two_pow
  nlinarith

/-! ### Exercise 3 : g(k) where k+1 = 2^m (2j+1), g(k) = j/(m+1) -/

def g (m j : ℕ) : ℚ := (j : ℚ) / (m + 1)

example : (11 : ℕ) + 1 = 2 ^ 2 * (2 * 1 + 1) := by decide
example : g 2 1 = 1 / 3 := by norm_num [g]

example : (19 : ℕ) + 1 = 2 ^ 2 * (2 * 2 + 1) := by decide
example : g 2 2 = 2 / 3 := by norm_num [g]

example : (287 : ℕ) + 1 = 2 ^ 5 * (2 * 4 + 1) := by decide
example : g 5 4 = 2 / 3 := by norm_num [g]

/-! ### Exercise 4.1 : 小數位 -/

-- 1/2 = 0.5000..., 5/9 = 0.5555..., 1/3 = 0.3333...
-- 第 (n+1) 位小數 = ⌊10^(n+1) x⌋ % 10
def digit (x : ℚ) (n : ℕ) : ℤ := ⌊x * 10 ^ (n + 1)⌋ % 10

example : digit (1 / 2) 0 = 5 := by decide +kernel
example : digit (5 / 9) 1 = 5 := by decide +kernel
example : digit (1 / 3) 3 = 3 := by decide +kernel
-- 2.5 不在 (0,1)，所以 d_2 = 0（由定義，無需計算）

/-! ### Exercise 4.2 : f(n) = 1，y = 0.999... = 1 -/

example : ∑' k : ℕ, (9 : ℝ) / 10 ^ (k + 1) = 1 := by
  have h : ∑' k : ℕ, (9 : ℝ) / 10 ^ (k + 1) = (9 / 10) * ∑' k : ℕ, (1 / 10 : ℝ) ^ k := by
    rw [← tsum_mul_left]
    congr 1
    ext k
    rw [pow_succ, one_div, inv_pow]
    field_simp
  rw [h, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num
