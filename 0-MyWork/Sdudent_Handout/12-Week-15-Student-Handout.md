---
module: 12
title: Week 15 Student Handout
week: 15
audience: students
---

# Week 15 Student Handout: Reading Calculus in Lean; Sizes of Infinite Sets

- Section 1, calculus in Lean: reading Mathlib's statements about limits, derivatives and integrals. You do not write Lean this week.
- Section 2, comparing the sizes of infinite sets: the Schröder–Bernstein theorem, $\mathbb Q$ and $\mathbb N$ have the same size, $\mathbb R$ is uncountable.
- The exercises are handed out separately, in the In-class Practice. Each exercise names the section of this handout it practises.

## 1. Calculus in Lean

- Mathlib has almost every theorem from your calculus course. This section shows you how to read their statements.
- You read a statement the same way as before: before the colon are the variables and the hypotheses ("Let …"), after the colon is the conclusion.

### Limits: `Tendsto`

- `Tendsto f F G` reads: as $x$ moves in the way `F` describes, $f(x)$ moves in the way `G` describes.

| Lean | Meaning |
|---|---|
| `𝓝[≠] a` | $x\to a$, ignoring $x=a$ |
| `𝓝[>] a`, `𝓝[<] a` | $x\to a^+$, $x\to a^-$ |
| `𝓝 L` | tends to $L$ |
| `atTop`, `atBot` | tends to $\infty$, $-\infty$ |

- Examples:
  - $\lim_{x\to a}f(x)=L$: `Tendsto f (𝓝[≠] a) (𝓝 L)`
  - $\lim_{x\to\infty}f(x)=L$: `Tendsto f atTop (𝓝 L)`
  - $\lim_{x\to a^+}f(x)=\infty$: `Tendsto f (𝓝[>] a) atTop`
- `𝓝[≠] a` is the "$0<$" in $0<|x-a|<\delta$: a limit does not look at $f(a)$.
- `Limit f a L` from Week 5 (the ε-δ definition) is equivalent to `Tendsto f (𝓝[≠] a) (𝓝 L)`, and this can be proved in Lean.

### Continuity, derivatives, integrals

| Calculus | Lean |
|---|---|
| $f$ is continuous at $a$ | `ContinuousAt f a` |
| $f$ is continuous everywhere | `Continuous f` |
| $f$ is continuous on $[a,b]$ | `ContinuousOn f (Set.Icc a b)` |
| $f$ is differentiable at $a$ and $f'(a)=L$ | `HasDerivAt f L a` |
| $f$ is differentiable at $a$ | `DifferentiableAt ℝ f a` |
| $f$ is differentiable on $(a,b)$ | `DifferentiableOn ℝ f (Set.Ioo a b)` |
| $f'(a)$ | `deriv f a` |
| $\int_a^b f(x)\,dx$ | `∫ x in a..b, f x` |
| $f$ is integrable between $a$ and $b$ | `IntervalIntegrable f volume a b` |
| $[a,b]$, $(a,b)$ | `Set.Icc a b`, `Set.Ioo a b` |
| the closed interval between $a$ and $b$ (whichever is larger) | `Set.uIcc a b` |
| $1/x$ | `x⁻¹` |

- `fun x => f x * g x` is the function $x\mapsto f(x)g(x)$; `f '' S` is the image of $S$ under $f$ (Week 9).

### Default values

- A Lean function has a value at every point. Where mathematics leaves something undefined, Mathlib uses the default value $0$:
  - $x/0=0$ and $0^{-1}=0$.
  - If $f$ is not differentiable at $a$, then `deriv f a` is $0$.
- So `deriv f a = L` does not say that $f$ is differentiable at $a$. "$f$ is differentiable at $a$ and $f'(a)=L$" is written `HasDerivAt f L a`.
- When a Mathlib theorem uses `deriv`, its hypotheses guarantee differentiability, so the `deriv` in the conclusion is the real derivative.

```lean
example : (0 : ℝ)⁻¹ = 0 := inv_zero
-- |x| is not differentiable at 0, so deriv gives the default value 0
example : deriv (fun x : ℝ => |x|) 0 = 0 :=
  deriv_zero_of_not_differentiableAt not_differentiableAt_abs_zero
```

- Exercise 1 in the In-class Practice: read ten theorems from Mathlib and write each one as a mathematical sentence.

## 2. Comparing the sizes of infinite sets

- From Week 10:
  - $A$ and $B$ have the same size: there is a bijection from $A$ to $B$.
  - Countable: there is a surjection from $\mathbb N$ onto it.
  - $\mathbb Z$ and $\mathbb N$ have the same size (zigzag); $\mathcal P(\mathbb N)$ is uncountable (Cantor).

### Basic properties

| Property | Reason |
|---|---|
| "Same size" is reflexive, symmetric and transitive | The identity function is a bijection; the inverse of a bijection is a bijection; a composition of bijections is a bijection |
| A finite nonempty set is countable | List its elements as $s_0,\dots,s_{m-1}$, and send every $k\ge m$ to $s_0$ |
| Let $A$ be nonempty. $A$ is countable ⟺ there is an injection $A\to\mathbb N$ | ⇒: a surjection $\mathbb N\to A$ has a right inverse (Week 9), and a right inverse is injective. ⇐: fix $a_0\in A$; send $n$ to its preimage if $n$ is a value of the injection, and to $a_0$ otherwise |
| A nonempty subset of a countable set is countable | Use the previous row: an injection restricted to a subset is still injective |
| If there is a surjection $A\to B$ and $A$ is countable, then $B$ is countable | A composition of surjections is a surjection |

- By the third row, to prove that a set is countable, it is enough to construct an injection into $\mathbb N$.
- To prove "the same size as $\mathbb N$" you need a bijection. Constructing a bijection directly is often hard; the next theorem says that one injection in each direction is enough.

### Example: the Schröder–Bernstein theorem

> **Proposition.** If there are injections $f:A\to B$ and $g:B\to A$, then there is a bijection from $A$ to $B$.

Idea:
- Each $x\in A$ goes either to $f(x)$ or, if $x$ is a value of $g$, to $g^{-1}(x)$, the element that $g$ sends to $x$.
- An element that is not a value of $g$ can only use $f$.
- If $x$ uses $f$, then $f(x)$ is taken. If $g(f(x))$ used $g^{-1}$, it would also go to $f(x)$, so $g(f(x))$ can only use $f$ as well.
- Collect the elements that "can only use $f$" into a set $C$; all other elements use $g^{-1}$.

> **Proof.** Let $C_0=A\setminus g(B)$, the elements of $A$ that are not values of $g$.\
> For each $n$, let $C_{n+1}=g(f(C_n))$. Let $C=C_0\cup C_1\cup C_2\cup\cdots$.\
> If $x\notin C$, then $x\notin C_0$, so $x$ is a value of $g$. $g$ is injective, so there is exactly one $y\in B$ with $g(y)=x$; call it $g^{-1}(x)$.\
> Define $h:A\to B$ by $h(x)=f(x)$ for $x\in C$ and $h(x)=g^{-1}(x)$ for $x\notin C$.\
> **Injective.** Suppose $h(x)=h(x')$.\
> If $x,x'\in C$: $f(x)=f(x')$. $f$ is injective, so $x=x'$.\
> If $x,x'\notin C$: $g^{-1}(x)=g^{-1}(x')$. Apply $g$ to both sides to get $x=x'$.\
> If $x\in C$ and $x'\notin C$: $f(x)=g^{-1}(x')$. Apply $g$ to both sides to get $x'=g(f(x))$.\
> $x\in C_n$ for some $n$, so $x'\in C_{n+1}\subseteq C$, a contradiction.\
> (The case $x\notin C$, $x'\in C$ is the same.)\
> **Surjective.** Take any $y\in B$.\
> If $g(y)\notin C$: $h(g(y))=g^{-1}(g(y))=y$.\
> If $g(y)\in C$: $g(y)$ is a value of $g$, so it is not in $C_0$; hence $g(y)\in C_{n+1}=g(f(C_n))$ for some $n$.\
> Take $x\in C_n$ with $g(y)=g(f(x))$. $g$ is injective, so $y=f(x)$.\
> $x\in C$, so $h(x)=f(x)=y$.\
> So $h$ is a bijection. ∎

Mathlib already has this theorem:

```lean
theorem schroeder_bernstein {A B : Type} (f : A → B) (g : B → A)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ h : A → B, Function.Bijective h :=
  Function.Embedding.schroeder_bernstein hf hg
```

- Exercises 2–4 in the In-class Practice give complete proofs of three facts: $\mathbb Q$ and $\mathbb N$ have the same size; a countable union of countable sets is countable; $\mathbb R$ is uncountable.

## Note: importing other files

- `import Mathlib` at the top of a file loads all of Mathlib; only then can the file use Mathlib's definitions and theorems.
- Mathlib consists of thousands of files, and each of them also starts with `import` lines that load the files it needs.
- If you import only the part you need, the file opens faster. For example, `import Mathlib.Data.Real.Basic` loads only the basics of the real numbers and takes less than half the time of `import Mathlib`.
- The price: theorems that are not loaded cannot be used. With that line at the top, writing `intermediate_value_Icc` makes Lean report ``Unknown identifier `intermediate_value_Icc` ``.
- You can import your own files too. If you write the theorem of Exercise 3 with its full proof in `Examples/UnionCountable.lean` in the course folder, another file that starts with `import Examples.UnionCountable` can use `union_of_countable` directly.
- Folders in the file name are separated by `.`: `Examples/UnionCountable.lean` becomes `Examples.UnionCountable`.
- `import` may only appear at the very beginning of a file. If it comes after another command, Lean reports an error.

## Key points this week

- `Tendsto f F G`: as $x$ moves as `F` says, $f(x)$ moves as `G` says. $\lim_{x\to a}$ uses `𝓝[≠] a`, which ignores $x=a$.
- `HasDerivAt f L a` says "differentiable, and the derivative is $L$"; at a point where $f$ is not differentiable, `deriv f a` is the default value $0$.
- When you read a Mathlib theorem, write out every hypothesis before the colon.
- One injection in each direction makes two sets the same size (Schröder–Bernstein).
- To prove that a set is countable, an injection into $\mathbb N$ is enough.
- $\mathbb Q$ and $\mathbb N$ have the same size; a countable union of countable sets is countable; $\mathbb R$ is uncountable (diagonal argument).
