---
module: 8
title: Week 10 In-class Practice
week: 10
audience: students
---

# Week 10 In-class Practice

The exercises we do in class: Exercise 1, Exercise 3 and Exercise 5. The rest are in the [Week 10 Homework](08-Week-10-Homework.md). Each exercise names the section of the [Week 10 Student Handout](08-Week-10-Student-Handout.md) it practises. All exercises are also in `08-Week-10-Exercises.lean`.

Exercise 1 asks for proofs in words and Lean. Exercises 3 and 5 give you the Lean; you write the proofs in words. Proofs in words may be in Chinese or English; write them one step per line.

Hand in one `.md` file. Label each answer with its number (`1.1`, `3`, `5.2`, and so on). Put your Lean code in a code block that starts with ` ```lean `.

---

## Exercise 1: Inclusion and intersection

*Handout section: 1. A set is a proposition*

For each of the two statements below, write the proof in words first, then replace the `sorry` with a Lean proof.

**1.1** Prove: $A\subseteq B$ if and only if $A\cap B=A$.

**1.2** The statement is the second `example` below.

- `x ∈ A ∩ B` is `x ∈ A ∧ x ∈ B` (`Set.mem_inter_iff`).
- To use `h : A ⊆ B`: from `hx : x ∈ A` you get `h hx : x ∈ B`.
- `by_cases hA : x ∈ A` splits into the cases $x\in A$ and $x\notin A$.

```lean
example {α : Type} (A B : Set α) : A ⊆ B ↔ A ∩ B = A := by
  sorry

example {α : Type} (A B C : Set α) (h1 : A ∩ B = A ∩ C) (h2 : A ∪ B = A ∪ C) : B = C := by
  sorry
```

---

## Exercise 3: Shrinking intervals

*Handout section: 2. Set operations*

Prove:

$$\bigcap_{n=1}^{\infty}\left(-\frac1n,\ \frac1n\right)=\{0\}.$$

Read the Lean proof below and write it as a proof in words.

- `ℕ+` is the positive integers $1,2,3,\ldots$. `Set.Ioo a b` is the open interval $(a,b)$.
- `exists_nat_gt a : ∃ n : ℕ, a < n`: every real number is smaller than some natural number.
- `↑n` in the Infoview means "$n$, viewed as a number of a larger type". For `i : ℕ+`, `↑↑i` is $i$ viewed first as a natural number, then as a real number. The value does not change.

```lean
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
```

---

## Exercise 5: Subsets of ℕ and 0–1 functions

*Handout section: 3. Power sets and countability*

Below is a definition, two statements with their proofs, and one more proof.

**5.1** Write each of the two statements as one mathematical sentence, without Lean notation.

**5.2** Write proofs in words of both statements.

**5.3** Using χ and Cantor's theorem, prove: there is no surjection from $\mathbb N$ onto the set of functions from $\mathbb N$ to $\{0,1\}$. Proof in words only. The last Lean proof below is a hint.

- The values 0 and 1 here are natural numbers. You may read them as "no" and "yes" (or false and true); that makes no difference to the mathematics.
- `open Classical` and `noncomputable` only let us write `if n ∈ A then … else …`; ignore them.
- `congrFun : f = g → ∀ x, f x = g x`: equal functions are equal at every point.
- `a <;> b`: run `b` on every case that `a` produces.
- `cantor` is Cantor's theorem from the handout. It is in `08-Week-10-Exercises.lean`.

```lean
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
```
