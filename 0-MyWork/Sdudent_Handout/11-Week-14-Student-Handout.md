---
module: 11
title: Week 14 Student Handout
week: 14
audience: students
---

# Week 14 Student Handout: Checking Conjectures with Lean

- Section 0, when to use Lean: you make a claim, and Lean checks whether it is true.
- Section 1, matrices in Lean.
- Section 2, guessing a formula from examples.
- Section 3, true or false: things you define yourself.
- Section 4, true or false: statements for all $n$.
- The exercises are handed out separately, in the In-class Practice. Each exercise names the section of this handout it practises.

## 0. When to use Lean

### Three situations

- **You have a conjecture**: you computed a few examples, saw a pattern, and want to know whether it always holds.
- **The argument is long**: for example, a proof written by an AI, and you worry that one of its steps is wrong.
- **Computation software cannot do it**: software such as Wolfram Alpha computes concrete numbers and formulas, but it cannot decide a statement that holds "for all $n$", and it does not know the things you define yourself.

### You check the statement; Lean checks the proof

- Lean does not compute the answer for you. You make a claim, and Lean checks its proof.
- If the proof passes the two checks below, the claim is true. So you do not have to understand the proof; you only have to make sure that **what is proved is your claim**.
- If the statement is wrong, then however correct the proof is, it proves something else. This week is about statements.
- To understand a proof, you can ask the agent to add comments to it.
- If the agent cannot prove a claim, that does not mean the claim is false. Only a proof of its negation shows that it is false.

### Two checks

1. **Statement**: it is your claim, or your claim with `¬` in front; the `def`s already in the file are unchanged. An extra assumption or a smaller range makes it a different claim.
2. **Axioms**: add a line `#print axioms name` at the end of the file. The output may contain only `propext`, `Classical.choice` and `Quot.sound` (or no axioms). If the proof is unfinished or has an error, `sorryAx` appears as well.

## 1. Matrices in Lean

| Math | Lean |
|---|---|
| $m\times n$ real matrix | `Matrix (Fin m) (Fin n) ℝ` |
| $\begin{pmatrix}1&2\\3&4\end{pmatrix}$ | `!![1, 2; 3, 4]`: commas separate the entries of a row, semicolons separate the rows |
| $A+B$, $AB$, $cA$ | `A + B`, `A * B`, `c • A` |
| $A^n$ | `A ^ n` ($n$ is a natural number; $A^0=I$) |
| identity matrix $I$, zero matrix | `1`, `0` |
| trace $\operatorname{tr}(A)$, determinant $\det(A)$ | `trace A`, `det A` (the file already starts with `open Matrix`) |

- The **trace** of a square matrix is the sum of its diagonal entries. Example: $\operatorname{tr}\begin{pmatrix}1&2\\3&4\end{pmatrix}=1+4=5$.
- The $2\times2$ determinant: $\det\begin{pmatrix}a&b\\c&d\end{pmatrix}=ad-bc$.
- First give the matrices names with `def`, then write statements. Where a proof is not written yet, `sorry` holds its place:

```lean
def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]
def B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem demo1 : A + 3 • B = !![1, 5; 6, 4] := by    -- A + 3B
  sorry

theorem demo2 : B ^ 2 = 1 := by                      -- B² = I
  sorry

theorem demo3 : A * 0 = 0 := by                      -- A times the zero matrix is the zero matrix
  sorry

theorem demo4 : trace A = 5 ∧ det A = -2 := by       -- tr(A) = 5 and det(A) = -2
  sorry
```

- After `theorem` comes the name, after the colon the statement, and after `:= by` the proof.
- Practise this section with Exercise 1 in the In-class Practice.

## 2. Guessing a formula from examples

- Compute a few examples, see a pattern, and you have a conjecture.
- However many examples you check, you have checked only finitely many $n$. "For all $n$" needs a proof.
- The traditional proof is by induction. This week the agent does it: if it proves your claim, the conjecture is right; if it proves the negation, the guess was wrong, and you go back and fix it.
- The claim must say clearly which $n$ it is about, for example "for all $n\ge1$". The agent's statement must have the same range.
- Practise this section with Exercise 2 in the In-class Practice.

## 3. True or false: things you define yourself

- To decide whether a claim is true or false:
  - if it is true, give a proof;
  - if it is false, give a **counterexample**: one concrete example where the claim fails.
- Check the counterexample by hand. It is made of concrete numbers, so checking it is easier than reading a Lean proof.
- You can find a counterexample yourself, or read it off the agent's proof: look for the concrete matrices in it.
- In linear algebra, you decide whether a subset $W$ of $V$ is a subspace with three conditions. This week we take them as the definition:

> **Definition.** Let $V$ be a vector space over the real numbers, and $W\subseteq V$. $W$ is a **subspace** if
> 1. $0\in W$;
> 2. for all $x,y\in W$, $x+y\in W$;
> 3. for every real number $c$ and every $x\in W$, $cx\in W$.

```lean
def IsSubspace {V : Type} [AddCommGroup V] [Module ℝ V] (W : Set V) : Prop :=
  (0 : V) ∈ W ∧
  (∀ x ∈ W, ∀ y ∈ W, x + y ∈ W) ∧
  (∀ c : ℝ, ∀ x ∈ W, c • x ∈ W)
```

- `[AddCommGroup V] [Module ℝ V]` means "$V$ is a vector space over the real numbers"; `W : Set V` is a subset of $V$.
- The three conditions are joined by "and" (`∧`), one for each condition of the definition.
- To show that $W$ is not a subspace, one failing condition is enough. A counterexample is a concrete element for which that condition fails.
- Practise this section with Exercise 3 in the In-class Practice.

## 4. True or false: statements for all $n$

- In Exercise 1 you compute $AB$ and $BA$: they are different, but their traces are equal. Is that a coincidence, or is it always true?
- Computation software can check only one concrete matrix at a time. A statement about "all $n\times n$ matrices" needs a proof.
- The other way round, to show that such a statement fails, one concrete $n$ and one choice of matrices are enough.
- Practise this section with Exercise 4 in the In-class Practice.

## Note: the dimension theorem and the first isomorphism theorem

- The **dimension theorem** of linear algebra: if $T:V\to W$ is a linear map and $V$ is finite-dimensional, then $\dim N(T)+\dim R(T)=\dim V$.
- A linear map preserves addition, so it is a homomorphism of additive groups. Apply the first isomorphism theorem from Week 13 to $T$:
  - $Tv=Tw$ exactly when $v-w\in N(T)$. So the class of $v$ is $[v]=v+N(T)$, the set $N(T)$ shifted by $v$.
  - The classes form $V/N(T)$. The addition $[v]+[w]=[v+w]$ and the scalar multiplication $c[v]=[cv]$ make it a vector space too.
  - $[v]\mapsto Tv$ is a linear map that is a one-to-one correspondence: $V/N(T)\cong R(T)$.
- Isomorphic spaces have the same dimension: $\dim V/N(T)=\dim R(T)$.
- $\dim V/N(T)=\dim V-\dim N(T)$: take a basis of $N(T)$ and extend it to a basis of $V$; the classes of the added vectors form a basis of $V/N(T)$.
- Together, $\dim R(T)=\dim V-\dim N(T)$, which is the dimension theorem.

## Key points this week

- Lean does not compute answers for you: you make a claim, and Lean checks the proof. When the two checks (statement, `#print axioms`) pass, you only need to understand the statement, not the proof.
- Ask the agent to "prove or disprove". If the agent cannot prove a claim, that does not mean the claim is false.
- First check: the agent's statement is exactly your claim, or your claim with `¬` in front.
- True or false: if true, give a proof; if false, give a counterexample and check it by hand.
- However many examples you check, you have checked only finitely many cases; "for all $n$" needs a proof.
