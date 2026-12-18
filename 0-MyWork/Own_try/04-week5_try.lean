import Mathlib

/-!
# Week 5 Homework lemmas collection

這個檔案搜集 `04-Week-5-Homework.md`（Exercise 1、2.2、3.2、4.2）
用到的全部 lemma / 形狀：

- 每個 lemma 先有一個最小的 isolated example（看它長什麼樣、怎麼用）；
- 最後一個區塊是四題 homework 的完整證明，和
  `HW/04-week5_hw_ans.md` 裡的 Lean code block 一模一樣。

編譯方式（在 repo 根目錄）：
  lake env lean 0-MyWork/Own_try/04-week5_try.lean
-/

-- Limit 的定義（Exercise 2.2 用；整個檔案只定義一次）
def Limit (f : ℝ → ℝ) (a L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < |x - a| ∧ |x - a| < δ → |f x - L| < ε

-- =====================================================================
-- Exercise 1 用到的工具
-- =====================================================================

-- abs_le : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b
-- .mp 拆開（把 |.| ≤ 變成兩個方向的不等式），.mpr 合起來。
example {x : ℝ} (hx : |x| ≤ 2) : -2 ≤ x ∧ x ≤ 2 := abs_le.mp hx
example {x : ℝ} (hx : -2 ≤ x ∧ x ≤ 2) : |x| ≤ 2 := abs_le.mpr hx

-- add_le_add_left : b ≤ c → ∀ a, b + a ≤ c + a
-- 注意：本專案（Lean v4.33.1 / Mathlib v4.33.1）的簽名是「b + a」在左邊，
-- 所以要得到「x 跟常數同一邊」的式子，直接餵常數進去即可。
example {x : ℝ} (h : -2 ≤ x) : (-2 : ℝ) + 2 ≤ x + 2 := add_le_add_left h 2
example {x : ℝ} (h : x ≤ 2) : x + 2 ≤ 2 + 2 := add_le_add_left h 2

-- 小結：|x| ≤ 2 → |x + 2| ≤ 4（Exercise 1 的第一步，獨立出來練習）
example {x : ℝ} (hx : |x| ≤ 2) : |x + 2| ≤ 4 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have h_left : (-2 : ℝ) + 2 ≤ x + 2 := add_le_add_left h1 2
  have h_right : x + 2 ≤ 2 + 2 := add_le_add_left h2 2
  -- -4 ≤ -2 + 2 ≤ x + 2 ≤ 2 + 2 ≤ 4，兩端用 norm_num 補齊
  exact abs_le.mpr ⟨le_trans (by norm_num) h_left, le_trans h_right (by norm_num)⟩

-- congrArg abs (by ring)：絕對值裡面的兩個式子相等（ring 證明），
-- 所以絕對值本身也相等。這是「換掉 |.| 裡面的式子」的標準寫法。
example (x : ℝ) : |x ^ 2 - 4| = |(x - 2) * (x + 2)| := congrArg abs (by ring)

-- abs_mul a b : |a * b| = |a| * |b|
example (x : ℝ) : |(x - 2) * (x + 2)| = |x - 2| * |x + 2| := abs_mul _ _

-- abs_nonneg a : 0 ≤ |a|
example (x : ℝ) : 0 ≤ |x - 2| := abs_nonneg _

-- mul_le_mul_of_nonneg_left : b ≤ c → 0 ≤ a → a * b ≤ a * c
-- 把「b ≤ c」兩邊都乘上非負的 a = |x - 2|。
example {x : ℝ} (h : |x + 2| ≤ 4) : |x - 2| * |x + 2| ≤ |x - 2| * 4 :=
  mul_le_mul_of_nonneg_left h (abs_nonneg _)

-- =====================================================================
-- Exercise 2.2 用到的工具
-- =====================================================================

-- div_pos : 0 < a → 0 < b → 0 < a / b
example {ε : ℝ} (hε : 0 < ε) : 0 < ε / 5 := div_pos hε (by norm_num)

-- lt_min : a < b → a < c → a < min b c
-- 所以 δ = min 1 (ε / 5) 是正的：0 < 1 且 0 < ε / 5。
example {ε : ℝ} (hε : 0 < ε) : 0 < min 1 (ε / 5) :=
  lt_min (by norm_num) (div_pos hε (by norm_num))

-- min_le_left a b : min a b ≤ a，min_le_right a b : min a b ≤ b
-- lt_of_lt_of_le : a < b → b ≤ c → a < c
-- 所以 |x - 2| < min 1 (ε / 5) 可以同時拆成兩個「<」。
example {t ε : ℝ} (h : t < min 1 (ε / 5)) : t < 1 ∧ t < ε / 5 :=
  ⟨lt_of_lt_of_le h (min_le_left 1 (ε / 5)),
   lt_of_lt_of_le h (min_le_right 1 (ε / 5))⟩

-- abs_lt : |a| < b ↔ -b < a ∧ a < b
-- .mp 拆開、.mpr 合起來。Exercise 2.2 里這一步用在 |x - 2| < 1 → |x + 2| < 5：
example (x : ℝ) (h : |x - 2| < 1) : |x + 2| < 5 := by
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  rw [abs_lt]
  -- hl : -1 < x - 2（所以 1 < x），hr : x - 2 < 1（所以 x < 3）
  -- 目標 -5 < x + 2 ∧ x + 2 < 5，兩邊各加 2 這類常數運算交給 linarith
  exact ⟨by linarith, by linarith⟩

-- le_of_lt : a < b → a ≤ b（把「< 5」放寬成「≤ 5」，接下面那條 ≤ 的 lemma）
example {x : ℝ} (h : |x + 2| < 5) : |x + 2| ≤ 5 := le_of_lt h

-- mul_lt_mul_of_pos_right : b < c → 0 < a → b * a < c * a
-- 把 |x - 2| < ε / 5 兩邊都乘上正的 5。
example {x ε : ℝ} (h : |x - 2| < ε / 5) : |x - 2| * 5 < (ε / 5) * 5 :=
  mul_lt_mul_of_pos_right h (by norm_num)

-- 小結：Exercise 2.2 的估計鏈（≤ 接 <，calc 可以這樣混接）
example {x ε : ℝ} (h1 : |x - 2| < ε / 5) (h2 : |x + 2| < 5) :
    |x - 2| * |x + 2| < ε := by
  calc
    |x - 2| * |x + 2| ≤ |x - 2| * 5 :=
      mul_le_mul_of_nonneg_left (le_of_lt h2) (abs_nonneg _)
    _ < (ε / 5) * 5 := mul_lt_mul_of_pos_right h1 (by norm_num)
    _ = ε := by ring

-- =====================================================================
-- Exercise 3.2 用到的工具
-- =====================================================================

-- abs_pos : 0 < |a| ↔ a ≠ 0
example {a : ℝ} (ha : a ≠ 0) : 0 < |a| := abs_pos.mpr ha

-- by_contra 的形狀：在「a = 0」用不了直接證明時，假設 ha : ¬ a = 0，
-- 目標變成 False，找出矛盾即可結束（見下面 Exercise 3.2 的完整證明）。

-- lt_irrefl a : ¬ a < a —— 「|a| < |a|」這種自相矛盾的式子交給它
example {a : ℝ} (h : |a| < |a|) : False := lt_irrefl _ h

-- 對照：∀ ε > 0 的假設怎麼用 —— 餵進「值」和「它 > 0 的證明」兩樣東西；
-- 這裡把值取成 ε := |a|，就得到 |a| < |a|，矛盾。
example {a : ℝ} (h : ∀ ε > 0, |a| < ε) (ha : a ≠ 0) : False := by
  have hpos : 0 < |a| := abs_pos.mpr ha
  exact lt_irrefl _ (h |a| hpos)

-- =====================================================================
-- Exercise 4.2 用到的工具
-- =====================================================================

-- 用一個 ↔ 假設：h.mp 是「⇒」方向（P → Q），h.mpr 是「⇐」方向（Q → P）
example {P Q : Prop} (h : P ↔ Q) (hp : P) : Q := h.mp hp
example {P Q : Prop} (h : P ↔ Q) (hq : Q) : P := h.mpr hq

-- 自指模式（barber paradox 的骨架，抽掉「理髮師」只剩邏輯）：
-- 假設 P ↔ ¬P，取 P 本身做 x，就同時得到 P 和 ¬P，矛盾。
example {P : Prop} (h : P ↔ ¬ P) : False := by
  have hnp : ¬ P := by
    intro hp
    exact (h.mp hp) hp
  exact hnp (h.mpr hnp)

-- =====================================================================
-- Homework 完整證明（Exercise 1、2.2、3.2、4.2）
-- =====================================================================

-- Exercise 1: An estimate
example : ∀ x : ℝ, |x| ≤ 2 → |x ^ 2 - 4| ≤ 4 * |x - 2| := by
  intro x hx
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have h_left : (-2 : ℝ) + 2 ≤ x + 2 := add_le_add_left h1 2
  have h_right : x + 2 ≤ 2 + 2 := add_le_add_left h2 2
  have h3 : |x + 2| ≤ 4 :=
    abs_le.mpr ⟨le_trans (by norm_num) h_left, le_trans h_right (by norm_num)⟩
  calc
    |x ^ 2 - 4| = |(x - 2) * (x + 2)| := congrArg abs (by ring)
    _ = |x - 2| * |x + 2| := abs_mul _ _
    _ ≤ |x - 2| * 4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ = 4 * |x - 2| := by ring

-- Exercise 2.2: The limit of x^2
example {f : ℝ → ℝ} (hf : ∀ x, f x = x ^ 2) : Limit f 2 4 := by
  intro ε hε
  use min 1 (ε / 5)
  constructor
  · exact lt_min (by norm_num) (div_pos hε (by norm_num))
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    have h1a : |x - 2| < 1 := lt_of_lt_of_le h1 (min_le_left 1 (ε / 5))
    have h1b : |x - 2| < ε / 5 := lt_of_lt_of_le h1 (min_le_right 1 (ε / 5))
    have hx2 : |x + 2| < 5 := by
      obtain ⟨hl, hr⟩ := abs_lt.mp h1a
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    rw [hf x]
    calc
      |x ^ 2 - 4| = |(x - 2) * (x + 2)| := congrArg abs (by ring)
      _ = |x - 2| * |x + 2| := abs_mul _ _
      _ ≤ |x - 2| * 5 := mul_le_mul_of_nonneg_left (le_of_lt hx2) (abs_nonneg _)
      _ < (ε / 5) * 5 := mul_lt_mul_of_pos_right h1b (by norm_num)
      _ = ε := by ring

-- Exercise 3.2: Smaller than every positive number
example {a : ℝ} (h : ∀ ε > 0, |a| < ε) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| := abs_pos.mpr ha
  have hlt : |a| < |a| := h |a| hpos
  exact lt_irrefl _ hlt

-- Exercise 4.2: The barber paradox
example {Man : Type} (shaves : Man → Man → Prop) (b : Man)
    (h : ∀ x, shaves b x ↔ ¬ shaves x x) : False := by
  have hb : ¬ shaves b b := by
    intro hb_self
    exact (h b).mp hb_self hb_self
  exact hb ((h b).mpr hb)
