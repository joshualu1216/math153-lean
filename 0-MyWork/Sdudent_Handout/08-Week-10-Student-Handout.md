---
module: 8
title: Week 10 Student Handout
week: 10
audience: students
---

# Week 10 Student Handout: Sets

- Section 1, a set is a proposition: membership, inclusion, equality.
- Section 2, set operations: union, intersection, complement, difference, product, and intersections of infinitely many sets.
- Section 3, power sets and countability: Cantor's theorem.
- Most exercises this week give you a complete Lean proof. Your job is to read it and write it as a proof in words. Only Exercise 1 asks you to write Lean.
- The exercises are handed out separately: the In-class Practice (done in class) and the Homework. Each exercise names the section of this handout it practises. The file `08-Week-10-Exercises.lean` contains all of them.
- Write proofs in words one step per line.

## 1. A set is a proposition

- A set is determined by its elements. "Is $x$ in $A$?" is a proposition: it is either true or false.
- Set-builder notation $\{x\mid P(x)\}$: $a\in\{x\mid P(x)\}$ means $P(a)$.

| Statement | Meaning | First step in words | Lean |
|---|---|---|---|
| $A\subseteq B$ | for every $x$, $x\in A\Rightarrow x\in B$ | "Let $x\in A$." Goal: $x\in B$ | `intro x hx` |
| $A=B$ | for every $x$, $x\in A\iff x\in B$ | two directions: $A\subseteq B$ and $B\subseteq A$ | `ext x`, then `constructor` |
| $A\not\subseteq B$ | some $x\in A$ has $x\notin B$ | "Take $x=\ldots$." Check both facts | |

- To use an inclusion `h : A ⊆ B`: from `hx : x ∈ A` you get `h hx : x ∈ B`.
- After `ext x`, use `simp only [Set.mem_…]` to turn membership into a proposition. The table in Section 2 lists what each `Set.mem_…` means.

### Example: solving an equation is proving two sets equal

> **Claim.** $\{x\in\mathbb R\mid x^2-3x+2=0\}=\{1,2\}$.

- Idea: ($\subseteq$) is the factor-then-split-into-cases argument from Week 3. ($\supseteq$) is substitution.

> **Proof.** Let $x$ be a real number.\
> ($\subseteq$) Suppose $x^2-3x+2=0$.\
> Factoring, $(x-1)(x-2)=0$, so $x-1=0$ or $x-2=0$.\
> If $x-1=0$, then $x=1$; if $x-2=0$, then $x=2$. In both cases $x\in\{1,2\}$.\
> ($\supseteq$) Suppose $x=1$ or $x=2$.\
> $1-3+2=0$ and $4-6+2=0$, so in both cases $x$ satisfies the equation. ∎

```lean
example : {x : ℝ | x ^ 2 - 3 * x + 2 = 0} = {1, 2} := by
  ext x                         -- let x be a real number
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  -- goal: x ^ 2 - 3 * x + 2 = 0 ↔ x = 1 ∨ x = 2
  constructor
  · intro hx                    -- (⊆) suppose x² - 3x + 2 = 0
    have h : (x - 1) * (x - 2) = 0 := by
      calc (x - 1) * (x - 2) = x ^ 2 - 3 * x + 2 := by ring
        _ = 0 := hx
    obtain h1 | h2 := mul_eq_zero.mp h
    · left
      exact sub_eq_zero.mp h1   -- x - 1 = 0 gives x = 1
    · right
      exact sub_eq_zero.mp h2
  · intro hx                    -- (⊇) suppose x = 1 or x = 2
    obtain h1 | h2 := hx
    · rw [h1]
      norm_num
    · rw [h2]
      norm_num
```

- `{1, 2}` is short for `{1} ∪ {2}`, so `x ∈ {1, 2}` becomes `x = 1 ∨ x = 2`.
- `sub_eq_zero : a - b = 0 ↔ a = b`.
- Practise this section with Exercise 1 in the In-class Practice.

### Reading a Lean proof

- From Exercise 2 on, the exercises give you a complete proof. To read one:
  - Read the statement line first, and say in one sentence what it claims.
  - After each line, look at the Infoview: how did the goal change, and which hypothesis is new?
  - In `have h : type := …`, the type is what `h` says. If you do not understand the right-hand side, change the line to `have h := …`; the Infoview then shows what `h` is.
  - For a lemma you do not know, use `#check name` to see its statement.
  - To see why a step is needed, delete or change it and see where Lean reports an error.
- Write the proof in words in the same order as the Lean, but do not translate line by line. Steps that only tidy up notation (`simp only`, `rw` that unfolds a definition) usually do not appear in the proof in words.
- Practise reading with Exercise 2 in the Homework.

## 2. Set operations

| Notation | Membership means | Name for `simp only` |
|---|---|---|
| `A ∪ B` | $x\in A$ or $x\in B$ | `Set.mem_union` |
| `A ∩ B` | $x\in A$ and $x\in B$ | `Set.mem_inter_iff` |
| `Aᶜ` | $x\notin A$ | `Set.mem_compl_iff` |
| `A \ B` | $x\in A$ and $x\notin B$ | `Set.mem_sdiff` |
| `A ×ˢ B` | a pair $p$ with $p.1\in A$ and $p.2\in B$ | `Set.mem_prod` |
| `⋂ n, A n` | for every $n$, $x\in A_n$ | `Set.mem_iInter` |
| `⋃ n, A n` | there is an $n$ with $x\in A_n$ | `Set.mem_iUnion` |

- Once membership is turned into a proposition, what is left is the Week 7 summary table: to use an "or", split into cases; to prove an "and", hand over both parts; "not in" means "being in leads to a contradiction".
- `⋂` and `⋃` are the intersection and union of infinitely many sets. They correspond to "for every" and "there exists".

### Example: De Morgan's law

> **Claim.** $(A\cup B)^c=A^c\cap B^c$.

- Idea: the left side says "not in $A\cup B$". The right side says "not in $A$, and not in $B$".

> **Proof.** Let $x$ be arbitrary.\
> ($\subseteq$) Suppose $x\notin A\cup B$.\
> If $x\in A$, then $x\in A\cup B$, a contradiction. So $x\notin A$.\
> In the same way $x\notin B$. So $x\in A^c\cap B^c$.\
> ($\supseteq$) Suppose $x\notin A$ and $x\notin B$.\
> If $x\in A\cup B$, then $x\in A$ or $x\in B$, and both cases contradict the assumption.\
> So $x\notin A\cup B$. ∎

```lean
example {α : Type} (A B : Set α) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff]
  -- goal: ¬(x ∈ A ∨ x ∈ B) ↔ x ∉ A ∧ x ∉ B
  constructor
  · intro h                     -- (⊆) suppose x ∉ A ∪ B
    constructor
    · intro hA                  -- if x ∈ A
      exact h (Or.inl hA)       -- then x ∈ A ∪ B, a contradiction
    · intro hB
      exact h (Or.inr hB)
  · intro h hAB                 -- (⊇) suppose x ∉ A and x ∉ B, and suppose x ∈ A ∪ B
    obtain hA | hB := hAB
    · exact h.1 hA
    · exact h.2 hB
```

- Practise this section with Exercise 3 in the In-class Practice and Exercise 4 in the Homework.

## 3. Power sets and countability

- The **power set** $\mathcal P(A)$ is the set of all subsets of $A$. $S\in\mathcal P(A)$ means $S\subseteq A$.
  - Example: $\mathcal P(\{1,2\})=\{\varnothing,\{1\},\{2\},\{1,2\}\}$. A set with $n$ elements has $2^n$ subsets.
  - Lean: the subsets of `X` form the type `Set X`.
- **Compare sizes with functions**:
  - A bijection from $A$ to $B$: $A$ and $B$ have the same size.
  - An injection from $A$ to $B$: $B$ is at least as large as $A$.
  - **Countable**: the elements can be listed one by one as number $0,1,2,\ldots$ (there is a surjection from $\mathbb N$ onto the set).
- Hilbert's hotel from Week 9: $\mathbb N$ and $\{1,2,3,\ldots\}$ have the same size. An infinite set can be as large as a part of itself.

### Example: Cantor's theorem

> **Claim.** For every set $X$, there is no surjection from $X$ onto $\mathcal P(X)$.

- Idea: let $f:X\to\mathcal P(X)$. Each $x$ gives a subset $f(x)$. Build a subset that differs from every $f(x)$: $S=\{x\mid x\notin f(x)\}$. $S$ and $f(x)$ must differ at the element $x$.

> **Proof.** Suppose $f:X\to\mathcal P(X)$ is surjective.\
> Let $S=\{x\in X\mid x\notin f(x)\}$.\
> Since $f$ is surjective, there is $x_0$ with $f(x_0)=S$.\
> If $x_0\in S$: by the definition of $S$, $x_0\notin f(x_0)=S$, a contradiction.\
> If $x_0\notin S$: then $x_0\notin f(x_0)$, so $x_0\in S$ by the definition of $S$, a contradiction.\
> Both cases give a contradiction, so $f$ is not surjective. ∎

```lean
theorem cantor {X : Type} (f : X → Set X) : ¬ Function.Surjective f := by
  intro hf                      -- suppose f is surjective
  let S : Set X := {x | x ∉ f x}
  obtain ⟨x₀, hx₀⟩ := hf S      -- hx₀ : f x₀ = S
  by_cases h : x₀ ∈ S
  · have h' : x₀ ∉ f x₀ := h    -- the definition of S
    rw [hx₀] at h'              -- h' : x₀ ∉ S
    exact h' h
  · have h' : x₀ ∈ f x₀ := by
      by_contra h''             -- if x₀ ∉ f x₀
      exact h h''               -- then x₀ ∈ S, a contradiction
    rw [hx₀] at h'              -- h' : x₀ ∈ S
    exact h h'
```

- A reading example: change `have h' : x₀ ∉ f x₀ := h` to `have h' := h`. The Infoview shows `h' : x₀ ∈ S`. Lean accepts the original line because, by the definition of $S$, $x_0\in S$ means exactly $x_0\notin f(x_0)$.
- The barber paradox from Week 5 is the same argument: the barber who shaves exactly those who do not shave themselves plays the role of $S$.
- Conclusion: $\mathcal P(X)$ is strictly larger than $X$. The map $x\mapsto\{x\}$ is an injection from $X$ to $\mathcal P(X)$, but there is no surjection.
- Practise this section with Exercise 5 in the In-class Practice and Exercise 6 in the Homework.

## Key points this week

- Every statement about sets starts by taking an arbitrary element: for $\subseteq$, "let $x\in A$"; for $=$, two directions.
- Operations become logic: ∪ is "or", ∩ is "and", ᶜ is "not in", ⋂ is "for every", ⋃ is "there exists".
- To read a Lean proof: watch the Infoview, drop the type of a `have` to see what it is, change a line to see what breaks.
- Cantor: $S=\{x\mid x\notin f(x)\}$ differs from every $f(x)$, so $\mathcal P(X)$ is larger than $X$.
- The integers are countable; the subsets of $\mathbb N$ (the same as the functions $\mathbb N\to\{0,1\}$) are not.

**Next week**: relations.
