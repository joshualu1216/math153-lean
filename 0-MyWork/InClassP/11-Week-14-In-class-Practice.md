---
module: 11
title: Week 14 In-class Practice
week: 14
audience: students
---

# Week 14 In-class Practice

The exercises we do in class: Exercises 1–4. There is no homework this week. Each exercise names the section of the [Week 14 Student Handout](11-Week-14-Student-Handout.md) it practises. The definitions and the statements of Exercise 1 are in `11-Week-14-In-class-Practice.lean`; the agent writes the rest of the Lean in the same file.

Hand in one `.md` file. Label each exercise with its number (`1`, `2`, `3.1`, and so on) and give what the exercise asks for. Put Lean code in a code block that starts with ` ```lean `, and paste the output of `#print axioms` after it. Hand computations, proofs in words and counterexamples may be in Chinese or English.

---

## Exercise 1: Computing with matrices

*Handout section: 1. Matrices in Lean*

$A=\begin{pmatrix}1&2\\3&4\end{pmatrix}$, $B=\begin{pmatrix}0&1\\1&0\end{pmatrix}$. The file already contains four statements:

```lean
theorem ex1_AB : A * B = !![0, 0; 0, 0] := by
  sorry

theorem ex1_BA : B * A = !![0, 0; 0, 0] := by
  sorry

theorem ex1_trAB : trace (A * B) = 0 := by
  sorry

theorem ex1_detBA : det (B * A) = 0 := by
  sorry
```

1. Compute $AB$, $BA$, $\operatorname{tr}(AB)$ and $\det(BA)$ by hand, and replace each `0` in the statements with your result.
2. Ask the agent to fill in the proofs. If it cannot, recompute first.
3. Check that the agent did not change the statements you filled in, and that `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.

- Hand in: your hand computations; the four `theorem`s and the output of `#print axioms`.

---

## Exercise 2: A formula for $M^n$

*Handout section: 2. Guessing a formula from examples*

$M=\begin{pmatrix}1&1\\0&2\end{pmatrix}$ (defined in the file as `M`).

1. Compute $M^2$, $M^3$ and $M^4$ by hand, and guess a formula for $M^n$.
2. Ask the agent to prove or disprove your formula. If it proves the negation, fix the formula and try again.
3. Check that the statement is your formula (or its negation), that `M` is unchanged, and that `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.

- Hand in: your hand computations; the final formula that holds; the `theorem` and the output of `#print axioms`. No proof in words.

---

## Exercise 3: Subspaces

*Handout section: 3. True or false: things you define yourself*

True or false? ($X$ and $C$ are $2\times2$ real matrices.)

1. For every $C$, $W_1=\{X\mid XC=CX\}$ is a subspace.
2. $W_2=\{X\mid X^2=X\}$ is a subspace.

For each part, ask the agent to prove or disprove the claim. Check that the statement is the claim (or its negation), that `IsSubspace` is unchanged, and that `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.

- Hand in: the `theorem` and the output of `#print axioms`; if the claim is true, a proof in words; if it is false, a counterexample (which condition fails, with which matrices), checked by hand.

---

## Exercise 4: Statements for all $n$

*Handout section: 4. True or false: statements for all $n$*

True or false?

1. For every natural number $n$ and all $n\times n$ real matrices $X,Y$, $\operatorname{tr}(XY)=\operatorname{tr}(YX)$.
2. For all $2\times2$ real matrices $X,Y$, if $XY=0$, then $YX=0$.

For each part, ask the agent to prove or disprove the claim. Check that the statement is the claim (or its negation), and that `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.

- Hand in: the `theorem` and the output of `#print axioms`; for part 2, a proof in words if the claim is true, or a counterexample checked by hand if it is false. No proof in words for part 1.
