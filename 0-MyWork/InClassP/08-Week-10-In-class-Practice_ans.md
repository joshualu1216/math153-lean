

# Week 10 In-class Practice



## Exercise 1: Inclusion and intersection


For each of the two statements below, write the proof in words first, then replace the `sorry` with a Lean proof.

**1.1** Prove: $A\subseteq B$ if and only if $A\cap B=A$.

  By departing the hypothesis to two parts,\
  (1) （往右邊）We have: For every $x$, $x\in A\Rightarrow x\in B$\
      （證明等式的往左）then for every $x\in A\Rightarrow x\in A$ and $x\in B$, since  $A\subseteq B$\
      （證明等是的往右）and for every $A\cap B=A$\
      $\Rightarrow x\in A$ and $x\in B$\
      for every $x\in A$ and $x\in B$, we have $x\in A$ ,since $A\subseteq B$. (or by definition $A\cap B=A$)

  (2) （往左邊）we have: For every $x$, ($x\in A$ and $x\in B$) $\iff x\in A$\
      


**1.2** The statement is the second `example` below.

- `x ∈ A ∩ B` is `x ∈ A ∧ x ∈ B` (`Set.mem_inter_iff`).
- To use `h : A ⊆ B`: from `hx : x ∈ A` you get `h hx : x ∈ B`.
- `by_cases hA : x ∈ A` splits into the cases $x\in A$ and $x\notin A$.

```lean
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
```

---

## Exercise 3: Shrinking intervals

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
