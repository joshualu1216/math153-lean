/-
Week 13: Groups, homomorphisms and the first isomorphism theorem. In-class Practice — Lean solutions.

This is the Lean solution version, separated into its own file. The questions are in
10-Week-13-In-class-Practice.md, and the hand-in file (Lean code blocks plus proofs in words)
is Week-13-In-class-Practice-Answers.md; the five code blocks there are exactly the exercise
solutions below (1.1, 1.2, 2, 3, 4).

The given context (`MyGroup`, `MyHom`, `cls`, `Classes`, `toCls`, `rep`, and their lemmas) is
kept unchanged so that this file compiles on its own. Only the `sorry`s in the exercises were
replaced with proofs:

1. The exercise is unchanged: the `theorem`, `instance` and `def` lines, and every part of the
   exercise that was already written, are exactly as before.
2. There are no errors (no red underlines) and no `declaration uses 'sorry'` warnings.
3. `#print axioms` check: `map_one'`, `map_inv'` and `injIso` do not depend on any axioms;
   `firstIso` depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

import Mathlib  -- 載入 Mathlib（本檔用到的基本工具）

/-! ## 1. Groups and homomorphisms -/

/-- A group: a set with a multiplication, an identity `1` and inverses `a⁻¹`,
satisfying the three axioms. -/
class MyGroup (G : Type) extends Mul G, One G, Inv G where  -- 定義群 MyGroup：以下欄位就是三條公理
  assoc : ∀ a b c : G, (a * b) * c = a * (b * c)  -- （公理一）結合律
  one_mul' : ∀ a : G, 1 * a = a  -- （公理二）左單位元
  mul_one' : ∀ a : G, a * 1 = a  -- （公理二）右單位元
  inv_mul' : ∀ a : G, a⁻¹ * a = 1  -- （公理三）左反元素
  mul_inv' : ∀ a : G, a * a⁻¹ = 1  -- （公理三）右反元素

/-- A homomorphism: a function with φ (a * b) = φ a * φ b. -/
structure MyHom (G H : Type) [MyGroup G] [MyGroup H] where  -- 定義同態 MyHom
  toFun : G → H  -- 同態的底層函數 φ
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b  -- 同態條件：φ(a*b) = φ(a)*φ(b)

variable {G H : Type} [MyGroup G] [MyGroup H]  -- 以下 G、H 都是群，省略在每行重複宣告

/-
Exercise 1.
1.1  A homomorphism sends 1 to 1 and inverses to inverses.
1.2  The image φ(G) is a group, with the multiplication of H.
An element `y` of `Image φ` is a pair: an element `y.1` of H, and a proof `y.2` that
some `a` has `φ.toFun a = y.1`.
-/
theorem map_one' (φ : MyHom G H) : φ.toFun 1 = 1 := by  -- 1.1（上）要證：φ(1) = 1
  have h : φ.toFun 1 = φ.toFun 1 * φ.toFun 1 := by  -- 先立中間事實 (∗)：φ(1) = φ(1)*φ(1)
    rw [← φ.map_mul, MyGroup.mul_one']  -- 證 (∗)：右邊先用 map_mul 反寫成 φ(1*1)，再用右單位元化成 φ(1)
  calc φ.toFun 1 = 1 * φ.toFun 1 := (MyGroup.one_mul' _).symm  -- calc 第一步：φ(1) = 1*φ(1)（左單位元公理的對稱寫法）
    _ = ((φ.toFun 1)⁻¹ * φ.toFun 1) * φ.toFun 1 := by rw [MyGroup.inv_mul']  -- 第二步：把 1 換成 φ(1)⁻¹*φ(1)（反元素公理，反寫）
    _ = (φ.toFun 1)⁻¹ * (φ.toFun 1 * φ.toFun 1) := MyGroup.assoc _ _ _  -- 第三步：用結合律移動括號
    _ = (φ.toFun 1)⁻¹ * φ.toFun 1 := by rw [← h]  -- 第四步：用 (∗) 把 φ(1)*φ(1) 換回 φ(1)
    _ = 1 := MyGroup.inv_mul' _  -- 第五步：用反元素公理得 1，證完 φ(1) = 1

theorem map_inv' (φ : MyHom G H) (a : G) : φ.toFun a⁻¹ = (φ.toFun a)⁻¹ := by  -- 1.1（下）要證：φ(a⁻¹) = (φ(a))⁻¹
  have h : φ.toFun a⁻¹ * φ.toFun a = 1 := by  -- 先立中間事實 (∗∗)：φ(a⁻¹)*φ(a) = 1
    rw [← φ.map_mul, MyGroup.inv_mul', map_one']  -- 證 (∗∗)：合成 φ(a⁻¹*a)，用反元素公理化成 φ(1)，再用上一步 φ(1) = 1
  calc φ.toFun a⁻¹ = φ.toFun a⁻¹ * 1 := (MyGroup.mul_one' _).symm  -- calc 第一步：φ(a⁻¹) = φ(a⁻¹)*1（右單位元公理的對稱寫法）
    _ = φ.toFun a⁻¹ * (φ.toFun a * (φ.toFun a)⁻¹) := by rw [MyGroup.mul_inv']  -- 第二步：把 1 換成 φ(a)*(φ(a))⁻¹（反元素公理，反寫）
    _ = (φ.toFun a⁻¹ * φ.toFun a) * (φ.toFun a)⁻¹ := (MyGroup.assoc _ _ _).symm  -- 第三步：用結合律（反方向）移動括號
    _ = 1 * (φ.toFun a)⁻¹ := by rw [h]  -- 第四步：用 (∗∗) 把括號內換成 1
    _ = (φ.toFun a)⁻¹ := MyGroup.one_mul' _  -- 第五步：用左單位元公理得 (φ(a))⁻¹，證完

def Image (φ : MyHom G H) : Type := {y : H // ∃ a, φ.toFun a = y}  -- 1.2 的對象：像 φ(G) = {y:H // ∃a, φ(a)=y}

instance (φ : MyHom G H) : MyGroup (Image φ) where  -- 宣稱像在 H 的運算下是群，逐欄位給出運算與公理
  mul y z := ⟨y.1 * z.1, by  -- 乘積的 .1 照 H 相乘，並開始證乘積仍在像裡
    obtain ⟨a, ha⟩ := y.2  -- 從 y.2 取出 a，使 φ(a) = y.1
    obtain ⟨b, hb⟩ := z.2  -- 從 z.2 取出 b，使 φ(b) = z.1
    exact ⟨a * b, by rw [φ.map_mul, ha, hb]⟩⟩  -- 取見證 a*b：φ(a*b) = φ(a)*φ(b) = y.1*z.1
  one := ⟨1, 1, map_one' φ⟩  -- 單位元取 ⟨1, 見證 1⟩，因為 φ(1) = 1（1.1）
  inv y := ⟨y.1⁻¹, by  -- 反元素的 .1 照 H 取逆，並開始證反元素仍在像裡
    obtain ⟨a, ha⟩ := y.2  -- 取出 a，使 φ(a) = y.1
    exact ⟨a⁻¹, by rw [map_inv', ha]⟩⟩  -- 取見證 a⁻¹：φ(a⁻¹) = (φ(a))⁻¹ = y.1⁻¹（1.1）
  assoc := by  -- 接著驗結合律
    intro a b c  -- 任取三個像中的元素 a、b、c
    apply Subtype.ext  -- 只需比較 .1（Subtype.ext：相等由 .1 相等決定）
    exact MyGroup.assoc a.1 b.1 c.1  -- .1 就是 H 裡的 (a.1*b.1)*c.1 = a.1*(b.1*c.1)，用 H 的結合律
  one_mul' := by  -- 驗左單位元
    intro a  -- 任取像中元素 a
    apply Subtype.ext  -- 只需比較 .1
    exact MyGroup.one_mul' a.1  -- .1 是 1*a.1，用 H 的左單位元公理
  mul_one' := by  -- 驗右單位元
    intro a  -- 任取像中元素 a
    apply Subtype.ext  -- 只需比較 .1
    exact MyGroup.mul_one' a.1  -- .1 是 a.1*1，用 H 的右單位元公理
  inv_mul' := by  -- 驗左反元素
    intro a  -- 任取像中元素 a
    apply Subtype.ext  -- 只需比較 .1
    exact MyGroup.inv_mul' a.1  -- .1 是 a.1⁻¹*a.1，用 H 的反元素公理
  mul_inv' := by  -- 驗右反元素
    intro a  -- 任取像中元素 a
    apply Subtype.ext  -- 只需比較 .1
    exact MyGroup.mul_inv' a.1  -- .1 是 a.1*a.1⁻¹，用 H 的反元素公理

/-! The classes of φ: [a] = {x | φ x = φ a}. These tools are given; use them freely. -/

def cls (φ : MyHom G H) (a : G) : Set G := {x | φ.toFun x = φ.toFun a}  -- 給定工具：類 [a] = {x | φ(x) = φ(a)}

/-- The set of all classes. -/
def Classes (φ : MyHom G H) : Type := {S : Set G // ∃ a, S = cls φ a}  -- 給定工具：所有類構成的類型

/-- The class [a] of a. -/
def toCls (φ : MyHom G H) (a : G) : Classes φ := ⟨cls φ a, a, rfl⟩  -- 給定工具：把 a 變成它的類 [a]

/-- [a] = [b] if and only if φ a = φ b. -/
theorem toCls_eq_iff (φ : MyHom G H) (a b : G) :  -- 給定工具：[a]=[b] 的充要條件（續下行）
    toCls φ a = toCls φ b ↔ φ.toFun a = φ.toFun b := by  -- 條件的右邊是 φ(a)=φ(b)，開始證明
  constructor  -- 把 iff 拆成 ⇒ 與 ⇐ 兩個方向
  · intro h  -- ⇒ 方向：設 [a] = [b]
    have ha : a ∈ cls φ a := rfl  -- a 當然在自己的類 cls φ a 裡
    have h2 : cls φ a = cls φ b := congrArg Subtype.val h  -- 對 h 取 .1，得兩個集合相等
    rw [h2] at ha  -- 把 ha 改寫成 a ∈ cls φ b
    exact ha  -- 即 φ(a) = φ(b)，⇒ 方向得證
  · intro h  -- ⇐ 方向：設 φ(a) = φ(b)
    apply Subtype.ext  -- 只需證兩個集合相等
    ext x  -- 對任意 x 比較成員關係
    show φ.toFun x = φ.toFun a ↔ φ.toFun x = φ.toFun b  -- 展開 cls 定義後要證的等式
    rw [h]  -- 用 φ(a)=φ(b) 改寫，兩邊變相同

theorem exists_rep (φ : MyHom G H) (S : Classes φ) : ∃ a, S = toCls φ a := by  -- 給定工具：每個類 S 都有代表元 a 使 S = [a]
  obtain ⟨a, ha⟩ := S.2  -- 從 S.2 取出 a 與集合的等式 ha
  exact ⟨a, Subtype.ext ha⟩  -- 用 Subtype.ext 把集合等式升成類的等式

/-- A representative of the class S. -/
noncomputable def rep {φ : MyHom G H} (S : Classes φ) : G := Classical.choose (exists_rep φ S)  -- 給定工具：用 Classical.choose 選代表元 rep S（非可計算）

/-- S is the class of its representative. -/
theorem rep_spec {φ : MyHom G H} (S : Classes φ) : S = toCls φ (rep S) :=  -- 給定工具 (c)：S = [rep S]（續下行）
  Classical.choose_spec (exists_rep φ S)  -- choose 的規格：選出的代表元滿足 exists_rep 給的條件

/-- The representative of [a] has the same image as a. -/
theorem toCls_rep {φ : MyHom G H} (a : G) : φ.toFun (rep (toCls φ a)) = φ.toFun a :=  -- 給定工具 (b)：φ(rep [a]) = φ(a)（續下行）
  (toCls_eq_iff φ _ _).mp (rep_spec (toCls φ a)).symm  -- 由 rep_spec 與 (a) 得到 φ(rep [a]) = φ(a)

/-
Exercise 2. The classes form a group: [a][b] = [ab], identity [1], inverse of [a] is [a⁻¹].
The product S * T is the class of `rep S * rep T`.
-/
noncomputable instance (φ : MyHom G H) : MyGroup (Classes φ) where  -- Exercise 2：宣稱類的集合是群（乘積、單位元、反元素是題目給定的定義）
  mul S T := toCls φ (rep S * rep T)  -- 乘積的定義：S*T = [rep S * rep T]
  one := toCls φ 1  -- 單位元的定義：[1]
  inv S := toCls φ (rep S)⁻¹  -- 反元素的定義：S⁻¹ = [(rep S)⁻¹]
  assoc := by  -- 驗結合律
    intro S T U  -- 任取三個類 S、T、U
    show toCls φ (rep (toCls φ (rep S * rep T)) * rep U) =  -- 展開定義：左邊 (S*T)*U 的樣子（續下行）
      toCls φ (rep S * rep (toCls φ (rep T * rep U)))  -- 右邊 S*(T*U) 的樣子
    rw [toCls_eq_iff, φ.map_mul, φ.map_mul, toCls_rep, toCls_rep, φ.map_mul, φ.map_mul]  -- 把類相等化成 φ 值相等，展開乘法，並用事實 (b) 消掉 rep[...] 的外層
    exact MyGroup.assoc _ _ _  -- 剩下 H 的結合律
  one_mul' := by  -- 驗左單位元：[1]*S = S
    intro S  -- 任取一個類 S
    show toCls φ (rep (toCls φ 1) * rep S) = S  -- 展開乘積定義
    refine Eq.trans ?_ (rep_spec S).symm  -- 右邊 S 先用事實 (c) 換成 [rep S]，只需證左邊等於 [rep S]
    rw [toCls_eq_iff, φ.map_mul, toCls_rep, map_one', MyGroup.one_mul']  -- 化成 φ 值：φ(rep [1])*φ(rep S)，用 (b)、1.1 與左單位元得 φ(rep S)
  mul_one' := by  -- 驗右單位元：S*[1] = S
    intro S  -- 任取一個類 S
    show toCls φ (rep S * rep (toCls φ 1)) = S  -- 展開乘積定義
    refine Eq.trans ?_ (rep_spec S).symm  -- 同上，把右邊 S 換成 [rep S]
    rw [toCls_eq_iff, φ.map_mul, toCls_rep, map_one', MyGroup.mul_one']  -- 化成 φ 值，用 (b)、1.1 與右單位元得 φ(rep S)
  inv_mul' := by  -- 驗左反元素：S⁻¹*S = [1]
    intro S  -- 任取一個類 S
    show toCls φ (rep (toCls φ (rep S)⁻¹) * rep S) = toCls φ 1  -- 展開乘積定義，右邊是 [1]
    rw [toCls_eq_iff, φ.map_mul, toCls_rep, map_inv', MyGroup.inv_mul', map_one']  -- 化成 φ 值，用 (b)、1.1 與反元素公理得 1 = φ(1)
  mul_inv' := by  -- 驗右反元素：S*S⁻¹ = [1]
    intro S  -- 任取一個類 S
    show toCls φ (rep S * rep (toCls φ (rep S)⁻¹)) = toCls φ 1  -- 展開乘積定義，右邊是 [1]
    rw [toCls_eq_iff, φ.map_mul, toCls_rep, map_inv', MyGroup.mul_inv', map_one']  -- 化成 φ 值，用 (b)、1.1 與反元素公理得 1 = φ(1)

/-! ## 2. Isomorphisms -/

/-- An isomorphism: a homomorphism that is a bijection. -/
structure MyIso (G H : Type) [MyGroup G] [MyGroup H] extends MyHom G H where  -- 給定定義：同構 = 同態再加上雙射
  bij : Function.Bijective toFun  -- 同構的雙射條件欄位

/-
Exercise 3. If φ is injective, then G is isomorphic to φ(G), by Ψ(a) = φ(a).
-/
def injIso (φ : MyHom G H) (hφ : Function.Injective φ.toFun) : MyIso G (Image φ) where  -- Exercise 3：φ 單射時，Ψ(a)=φ(a) 是 G 到像的同構
  toFun a := ⟨φ.toFun a, a, rfl⟩  -- Ψ 的定義（題目給定）：a ↦ ⟨φ(a), a, rfl⟩
  map_mul := by  -- 證 Ψ 是同態：Ψ(a*b) = Ψ(a)*Ψ(b)
    intro a b  -- 任取 a、b
    apply Subtype.ext  -- 只需比較 .1
    exact φ.map_mul a b  -- .1 的等式正是 φ 保持乘法
  bij := by  -- 證 Ψ 是雙射（拆成單射＋滿射）
    constructor  -- Bijective 拆成 injective 與 surjective 兩部分
    · intro a b h  -- 單射：設 Ψ(a) = Ψ(b)
      have h' : φ.toFun a = φ.toFun b := congrArg Subtype.val h  -- 對等式取 .1，得 φ(a) = φ(b)
      exact hφ h'  -- 用 φ 單射的假設 hφ，得 a = b
    · intro y  -- 滿射：任取 y ∈ 像
      obtain ⟨a, ha⟩ := y.2  -- 從 y.2 取出 a 使 φ(a) = y.1
      exact ⟨a, Subtype.ext ha⟩  -- 見證取 a：Ψ(a) 的 .1 = φ(a) = y.1，故 Ψ(a) = y

/-! ## 3. The first isomorphism theorem -/

/-
Exercise 4. The first isomorphism theorem: Ψ([a]) = φ(a) is an isomorphism from the group of
classes to φ(G). Here Ψ sends a class S to the image of its representative.
-/
noncomputable def firstIso (φ : MyHom G H) : MyIso (Classes φ) (Image φ) where  -- Exercise 4（第一同構定理）：Ψ(S)=φ(rep S) 是類的群到像的同構
  toFun S := ⟨φ.toFun (rep S), rep S, rfl⟩  -- Ψ 的定義（題目給定）：S ↦ ⟨φ(rep S), rep S, rfl⟩
  map_mul := by  -- 證 Ψ 是同態：Ψ(S*T) = Ψ(S)*Ψ(T)
    intro S T  -- 任取兩個類 S、T
    apply Subtype.ext  -- 只需比較 .1
    show φ.toFun (rep (toCls φ (rep S * rep T))) = φ.toFun (rep S) * φ.toFun (rep T)  -- 展開 S*T = [rep S * rep T] 後要證的等式
    rw [toCls_rep, φ.map_mul]  -- 左邊先用事實 (b) 化成 φ(rep S * rep T)，再用 φ 保持乘法
  bij := by  -- 證 Ψ 是雙射（拆成單射＋滿射）
    constructor  -- Bijective 拆成 injective 與 surjective 兩部分
    · intro S T h  -- 單射：設 Ψ(S) = Ψ(T)
      have h' : φ.toFun (rep S) = φ.toFun (rep T) := congrArg Subtype.val h  -- 對等式取 .1，得 φ(rep S) = φ(rep T)
      calc S = toCls φ (rep S) := rep_spec S  -- calc 第一步：S = [rep S]（事實 (c)）
        _ = toCls φ (rep T) := (toCls_eq_iff φ _ _).mpr h'  -- 第二步：由 φ 值相等得 [rep S] = [rep T]（事實 (a)）
        _ = T := (rep_spec T).symm  -- 第三步：[rep T] = T（事實 (c) 反向），故 S = T
    · intro y  -- 滿射：任取 y ∈ 像
      obtain ⟨a, ha⟩ := y.2  -- 從 y.2 取出 a 使 φ(a) = y.1
      refine ⟨toCls φ a, Subtype.ext ?_⟩  -- 見證取類 [a]，用 Subtype.ext 只剩比較 .1
      show φ.toFun (rep (toCls φ a)) = y.1  -- 要證的 .1 等式：φ(rep [a]) = y.1
      rw [toCls_rep]  -- 用事實 (b) 化成 φ(a) = y.1
      exact ha  -- 正是 ha，滿射得證
