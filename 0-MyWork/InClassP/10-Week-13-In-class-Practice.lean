/-
Week 13: Groups, homomorphisms and the first isomorphism theorem. In-class Practice.

This file is for running and reading the Lean. The questions and the hand-in instructions are
in 10-Week-13-In-class-Practice.md; hand in one .md file as described there.

From this week on, an AI agent writes the Lean. For each exercise, ask the agent to replace the
`sorry`s with proofs, then check its work in VS Code:
1. The exercise is unchanged: the `theorem`, `instance` and `def` lines, and every part of the
   exercise that was already written, are exactly as before.
2. There are no errors (no red underlines) and no `declaration uses 'sorry'` warnings.
3. Add a line `#print axioms name` at the end of the file. The Infoview may show only
   `does not depend on any axioms`, or some of `propext`, `Classical.choice`, `Quot.sound`.
-/

import Mathlib

/-! ## 1. Groups and homomorphisms -/

/-- A group: a set with a multiplication, an identity `1` and inverses `a⁻¹`,
satisfying the three axioms. -/
class MyGroup (G : Type) extends Mul G, One G, Inv G where
  assoc : ∀ a b c : G, (a * b) * c = a * (b * c)
  one_mul' : ∀ a : G, 1 * a = a
  mul_one' : ∀ a : G, a * 1 = a
  inv_mul' : ∀ a : G, a⁻¹ * a = 1
  mul_inv' : ∀ a : G, a * a⁻¹ = 1

/-- A homomorphism: a function with φ (a * b) = φ a * φ b. -/
structure MyHom (G H : Type) [MyGroup G] [MyGroup H] where
  toFun : G → H
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b

variable {G H : Type} [MyGroup G] [MyGroup H]

/-
Exercise 1.
1.1  A homomorphism sends 1 to 1 and inverses to inverses.
     For 1.1, add a comment (`-- ...`) after every line of the agent's two proofs.
1.2  The image φ(G) is a group, with the multiplication of H.
An element `y` of `Image φ` is a pair: an element `y.1` of H, and a proof `y.2` that
some `a` has `φ.toFun a = y.1`.
-/
theorem map_one' (φ : MyHom G H) : φ.toFun 1 = 1 := by
  sorry

theorem map_inv' (φ : MyHom G H) (a : G) : φ.toFun a⁻¹ = (φ.toFun a)⁻¹ := by
  sorry

def Image (φ : MyHom G H) : Type := {y : H // ∃ a, φ.toFun a = y}

instance (φ : MyHom G H) : MyGroup (Image φ) where
  mul y z := ⟨y.1 * z.1, sorry⟩
  one := ⟨1, sorry⟩
  inv y := ⟨y.1⁻¹, sorry⟩
  assoc := sorry
  one_mul' := sorry
  mul_one' := sorry
  inv_mul' := sorry
  mul_inv' := sorry

/-! The classes of φ: [a] = {x | φ x = φ a}. These tools are given; use them freely. -/

def cls (φ : MyHom G H) (a : G) : Set G := {x | φ.toFun x = φ.toFun a}

/-- The set of all classes. -/
def Classes (φ : MyHom G H) : Type := {S : Set G // ∃ a, S = cls φ a}

/-- The class [a] of a. -/
def toCls (φ : MyHom G H) (a : G) : Classes φ := ⟨cls φ a, a, rfl⟩

/-- [a] = [b] if and only if φ a = φ b. -/
theorem toCls_eq_iff (φ : MyHom G H) (a b : G) :
    toCls φ a = toCls φ b ↔ φ.toFun a = φ.toFun b := by
  constructor
  · intro h
    have ha : a ∈ cls φ a := rfl
    have h2 : cls φ a = cls φ b := congrArg Subtype.val h
    rw [h2] at ha
    exact ha
  · intro h
    apply Subtype.ext
    ext x
    show φ.toFun x = φ.toFun a ↔ φ.toFun x = φ.toFun b
    rw [h]

theorem exists_rep (φ : MyHom G H) (S : Classes φ) : ∃ a, S = toCls φ a := by
  obtain ⟨a, ha⟩ := S.2
  exact ⟨a, Subtype.ext ha⟩

/-- A representative of the class S. -/
noncomputable def rep {φ : MyHom G H} (S : Classes φ) : G := Classical.choose (exists_rep φ S)

/-- S is the class of its representative. -/
theorem rep_spec {φ : MyHom G H} (S : Classes φ) : S = toCls φ (rep S) :=
  Classical.choose_spec (exists_rep φ S)

/-- The representative of [a] has the same image as a. -/
theorem toCls_rep {φ : MyHom G H} (a : G) : φ.toFun (rep (toCls φ a)) = φ.toFun a :=
  (toCls_eq_iff φ _ _).mp (rep_spec (toCls φ a)).symm

/-
Exercise 2. The classes form a group: [a][b] = [ab], identity [1], inverse of [a] is [a⁻¹].
The product S * T is the class of `rep S * rep T`.
-/
noncomputable instance (φ : MyHom G H) : MyGroup (Classes φ) where
  mul S T := toCls φ (rep S * rep T)
  one := toCls φ 1
  inv S := toCls φ (rep S)⁻¹
  assoc := sorry
  one_mul' := sorry
  mul_one' := sorry
  inv_mul' := sorry
  mul_inv' := sorry

/-! ## 2. Isomorphisms -/

/-- An isomorphism: a homomorphism that is a bijection. -/
structure MyIso (G H : Type) [MyGroup G] [MyGroup H] extends MyHom G H where
  bij : Function.Bijective toFun

/-
Exercise 3. If φ is injective, then G is isomorphic to φ(G), by Ψ(a) = φ(a).
-/
def injIso (φ : MyHom G H) (hφ : Function.Injective φ.toFun) : MyIso G (Image φ) where
  toFun a := ⟨φ.toFun a, a, rfl⟩
  map_mul := sorry
  bij := sorry

/-! ## 3. The first isomorphism theorem -/

/-
Exercise 4. The first isomorphism theorem: Ψ([a]) = φ(a) is an isomorphism from the group of
classes to φ(G). Here Ψ sends a class S to the image of its representative.
-/
noncomputable def firstIso (φ : MyHom G H) : MyIso (Classes φ) (Image φ) where
  toFun S := ⟨φ.toFun (rep S), rep S, rfl⟩
  map_mul := sorry
  bij := sorry
