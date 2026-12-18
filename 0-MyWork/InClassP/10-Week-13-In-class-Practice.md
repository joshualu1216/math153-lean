---
module: 10
title: Week 13 In-class Practice
week: 13
audience: students
---

# Week 13 In-class Practice

The exercises we do in class: Exercises 1–4. There is no homework this week. Each exercise names the section of the [Week 13 Student Handout](10-Week-13-Student-Handout.md) it practises. The Lean for all four exercises is in `10-Week-13-In-class-Practice.lean`.

For every exercise:

1. Ask the agent to replace the `sorry`s in that exercise with proofs, using the instruction in Section 0 of the handout.
2. Make the three checks in Section 0 of the handout.
3. Write the agent's proof as a proof in words, one step per line. Proofs in words may be in Chinese or English.

Hand in one `.md` file. For each exercise, label it with its number (`1.1`, `2`, `4`, and so on), put the Lean code the agent wrote in a code block that starts with ` ```lean `, and then give your proof in words.

---

## Exercise 1: The image is a group

*Handout section: 1. Groups and homomorphisms*

Let $\varphi:G\to H$ be a homomorphism.

**1.1** A homomorphism sends the identity to the identity and inverses to inverses: $\varphi(1)=1$ and $\varphi(a^{-1})=\varphi(a)^{-1}$.

**1.2** The image $\varphi(G)$ is a group, with the operation of $H$. Prove that the product of two images, $1$, and the inverse of an image all lie in $\varphi(G)$, and then check the three axioms.

- An element of `Image φ` is a pair: an element $y\in H$ (`y.1`), and a proof that some $a$ has $\varphi(a)=y$ (`y.2`).

```lean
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
```

---

## Exercise 2: The classes form a group

*Handout section: 1. Groups and homomorphisms*

Prove that the classes form a group: the operation is $[a][b]=[ab]$, the identity is $[1]$, and the inverse of $[a]$ is $[a^{-1}]$.

- The product is computed with the representatives that `rep` picks: $S\cdot T$ is the class of `rep S` times `rep T`.
- Tools already written in the file (use them freely):

| Lean | Meaning |
|---|---|
| `Classes φ` | the set of all classes |
| `toCls φ a` | the class $[a]$ of $a$ |
| `toCls_eq_iff φ a b : toCls φ a = toCls φ b ↔ φ.toFun a = φ.toFun b` | $[a]=[b]\iff\varphi(a)=\varphi(b)$ (Week 11) |
| `rep S` | a representative of the class $S$ |
| `rep_spec S : S = toCls φ (rep S)` | $S$ is the class of its representative |
| `toCls_rep a : φ.toFun (rep (toCls φ a)) = φ.toFun a` | the representative of $[a]$ has the same image as $a$ |

```lean
noncomputable instance (φ : MyHom G H) : MyGroup (Classes φ) where
  mul S T := toCls φ (rep S * rep T)
  one := toCls φ 1
  inv S := toCls φ (rep S)⁻¹
  assoc := sorry
  one_mul' := sorry
  mul_one' := sorry
  inv_mul' := sorry
  mul_inv' := sorry
```

---

## Exercise 3: An injective homomorphism

*Handout section: 2. Isomorphisms*

Let $\varphi:G\to H$ be a homomorphism that is injective. Prove $G\cong\varphi(G)$. The exercise already defines $\Psi(a)=\varphi(a)$. Your proof in words has three parts: $\Psi$ is a homomorphism, injective, and surjective.

```lean
def injIso (φ : MyHom G H) (hφ : Function.Injective φ.toFun) : MyIso G (Image φ) where
  toFun a := ⟨φ.toFun a, a, rfl⟩
  map_mul := sorry
  bij := sorry
```

---

## Exercise 4: The first isomorphism theorem

*Handout section: 3. The first isomorphism theorem*

Prove the first isomorphism theorem. The exercise already defines $\Psi$: a class $S$ goes to the image of its representative. Your proof in words has three parts: $\Psi$ is a homomorphism, injective, and surjective.

```lean
noncomputable def firstIso (φ : MyHom G H) : MyIso (Classes φ) (Image φ) where
  toFun S := ⟨φ.toFun (rep S), rep S, rfl⟩
  map_mul := sorry
  bij := sorry
```
