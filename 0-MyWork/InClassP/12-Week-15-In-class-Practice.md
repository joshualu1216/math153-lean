---
module: 12
title: Week 15 In-class Practice
week: 15
audience: students
---

# Week 15 In-class Practice

The exercises we do in class: Exercises 1–4. There is no homework this week. Each exercise names the section of the [Week 15 Student Handout](12-Week-15-Student-Handout.md) it practises. You do not write Lean this week. The Lean code of all four exercises is also in `12-Week-15-In-class-Practice.lean`; you can open it in the editor and hover over a name to see what it means.

Hand in one `.md` file. Label each exercise with its number (`1`, `2.1`, `2.2`, and so on) and give what the exercise asks for. Your answers may be in Chinese or English.

---

## Exercise 1: Reading calculus theorems

*Handout section: 1. Calculus in Lean*

Each `example` below is a theorem that Mathlib has already proved (after `:=` is the name of the Mathlib theorem). Write each statement as one mathematical sentence, without Lean notation. Write out all the variables and all the hypotheses.

Sample: `example (f : ℝ → ℝ) (a : ℝ) (hf : DifferentiableAt ℝ f a) : ContinuousAt f a` becomes "Let $f:\mathbb R\to\mathbb R$. If $f$ is differentiable at $a$, then $f$ is continuous at $a$."

```lean
open Filter Topology MeasureTheory

-- 1.1 Limits
-- (1)
example (f g : ℝ → ℝ) (a L M : ℝ) (hf : Tendsto f (𝓝[≠] a) (𝓝 L))
    (hg : Tendsto g (𝓝[≠] a) (𝓝 M)) :
    Tendsto (fun x => f x + g x) (𝓝[≠] a) (𝓝 (L + M)) :=
  hf.add hg
-- (2)
example : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
-- (3)
example : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero

-- 1.2 Derivatives
-- (4)
example (f g : ℝ → ℝ) (a f' g' : ℝ) (hf : HasDerivAt f f' a) (hg : HasDerivAt g g' a) :
    HasDerivAt (fun x => f x * g x) (f' * g a + f a * g') a :=
  hf.mul hg
-- (5)
example (f g : ℝ → ℝ) (a f' g' : ℝ) (hf : HasDerivAt f f' a) (hg : HasDerivAt g g' (f a)) :
    HasDerivAt (fun x => g (f x)) (g' * f') a :=
  hg.comp a hf

-- 1.3 Theorems
-- (6)
example (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) :
    Set.Icc (f a) (f b) ⊆ f '' Set.Icc a b :=
  intermediate_value_Icc hab hf
-- (7)
example (f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ c ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f x ≤ f c :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hf
-- (8)
example (f : ℝ → ℝ) (a b : ℝ) (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hf' : DifferentiableOn ℝ f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b, deriv f c = (f b - f a) / (b - a) :=
  exists_deriv_eq_slope f hab hf hf'

-- 1.4 Integrals
-- (9)
example (f : ℝ → ℝ) (a b : ℝ) (hf : Continuous f) :
    deriv (fun x => ∫ t in a..x, f t) b = f b :=
  Continuous.deriv_integral f hf a b
-- (10)
example (F f : ℝ → ℝ) (a b : ℝ) (hF : ∀ x ∈ Set.uIcc a b, HasDerivAt F (f x) x)
    (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, f x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hF hf
```

- Hand in: one mathematical sentence for each of (1)–(10).

---

## Exercise 2: $\mathbb Q$ and $\mathbb N$ have the same size

*Handout section: 2. Comparing the sizes of infinite sets*

> **Proposition.** There is a bijection from $\mathbb Q$ to $\mathbb N$.
>
> **Proof.** By the Schröder–Bernstein theorem, it is enough to find an injection in each direction.\
> $\mathbb N\to\mathbb Q$: $n\mapsto n$ is an injection.\
> $\mathbb Q\to\mathbb N$ takes three steps.\
> Step 1, $a:\mathbb Q\to\mathbb Z\times\mathbb N$: write $q$ in lowest terms as $p/r$ with $r\ge1$, and let $a(q)=(p,r)$.\
> Every rational number has exactly one way to be written in lowest terms, so $a$ is a function.\
> If $a(q)=a(q')=(p,r)$, then $q=p/r=q'$, so $a$ is injective.\
> Step 2, $b:\mathbb Z\times\mathbb N\to\mathbb N\times\mathbb N$: $b(z,r)=(u(z),r)$.\
> Here $u$ is unzigzag from Exercise 6 of Week 10: $u(z)=2z-1$ for $z\ge1$ and $u(z)=-2z$ for $z\le0$. It is a bijection from $\mathbb Z$ to $\mathbb N$.\
> If $b(z,r)=b(z',r')$, then $u(z)=u(z')$ and $r=r'$. $u$ is injective, so $z=z'$.\
> Step 3, $c:\mathbb N\times\mathbb N\to\mathbb N$: $c(m,n)=2^m(2n+1)$.\
> Suppose $2^m(2n+1)=2^{m'}(2n'+1)$.\
> If $m<m'$, divide both sides by $2^m$ to get $2n+1=2^{m'-m}(2n'+1)$: the left side is odd and the right side is even, a contradiction.\
> In the same way $m>m'$ is impossible, so $m=m'$. Divide both sides by $2^m$ to get $2n+1=2n'+1$, so $n=n'$.\
> A composition of injections is injective (Week 9), so $c\circ b\circ a:\mathbb Q\to\mathbb N$ is injective.\
> By the Schröder–Bernstein theorem, there is a bijection from $\mathbb Q$ to $\mathbb N$. ∎

- `schroeder_bernstein` is the theorem stated in the Handout's example.

```lean
example : ∃ h : ℚ → ℕ, Function.Bijective h := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ℚ
  exact schroeder_bernstein f (fun n : ℕ => (n : ℚ)) hf Nat.cast_injective
```

1. Compute $c(b(a(-\tfrac68)))$.
2. Prove that $1$ is not a value of $c\circ b\circ a$. (So $c\circ b\circ a$ is not a bijection, which is why the proof needs the Schröder–Bernstein theorem.)

- Hand in: your computation for 1; a proof in words for 2.

---

## Exercise 3: A countable union of countable sets

*Handout section: 2. Comparing the sizes of infinite sets*

> **Proposition.** If $A_0,A_1,A_2,\dots$ are all countable, then $A_0\cup A_1\cup A_2\cup\cdots$ is countable.
>
> **Proof.** For each $n$, $A_n$ is countable; take a surjection $f_n$ from $\mathbb N$ onto $A_n$.\
> Every positive integer can be written as $2^m(2j+1)$: keep dividing by $2$ until an odd number is left. By Step 3 of Exercise 2, there is only one such way.\
> Define $g$: write $k+1$ as $2^m(2j+1)$, and let $g(k)=f_m(j)$.\
> $f_m(j)\in A_m$, so $g(k)$ is in the union.\
> Take any $a$ in the union. There is an $m$ with $a\in A_m$.\
> $f_m$ is a surjection, so there is a $j$ with $f_m(j)=a$.\
> Let $k=2^m(2j+1)-1$. Then $g(k)=f_m(j)=a$.\
> So $g$ is a surjection from $\mathbb N$ onto $A_0\cup A_1\cup A_2\cup\cdots$. ∎

- `Set.range f` is the set of all values of $f$. `Set.range f = A n` says: $f$ is a surjection from $\mathbb N$ onto $A_n$.

```lean
theorem union_of_countable {α : Type} (A : ℕ → Set α)
    (h : ∀ n, ∃ f : ℕ → α, Set.range f = A n) :
    ∃ g : ℕ → α, Set.range g = ⋃ n, A n := by
  sorry -- the proof is long and is left out here
```

- Let $A_m=\{\tfrac{j}{m+1} : j\in\mathbb N\}$ and $f_m(j)=\tfrac{j}{m+1}$. (The union of these $A_m$ is the set of all nonnegative rational numbers.) Compute $g(11)$, and find two different $k$ with $g(k)=\tfrac23$.
- Hand in: your computation.

---

## Exercise 4: $\mathbb R$ is uncountable

*Handout section: 2. Comparing the sizes of infinite sets*

- The proof below uses a fact about decimals that we accept without proof: every real number in $(0,1)$ has exactly one decimal expansion that does not end in infinitely many $9$s. For example, $\tfrac12$ is written $0.5000\ldots$, not $0.4999\ldots$.
- Hence, if two decimal expansions that do not end in infinitely many $9$s differ in one digit, they are different numbers.

> **Proposition.** There is no surjection from $\mathbb N$ onto $\mathbb R$.
>
> **Proof.** Take any function $f:\mathbb N\to\mathbb R$.\
> For each $n\in\mathbb N$, define a digit $d_n$:\
> if $f(n)\in(0,1)$, write $f(n)$ as a decimal that does not end in infinitely many $9$s, and let $d_n$ be its $(n+1)$-th digit after the decimal point;\
> if $f(n)\notin(0,1)$, let $d_n=0$.\
> Let $y=0.y_0y_1y_2\ldots$, where $y_n=6$ if $d_n=5$, and $y_n=5$ if $d_n\ne5$.\
> Every digit of $y$ is $5$ or $6$, so $0<y<1$, and this expansion does not end in infinitely many $9$s.\
> Suppose $y=f(n)$. Then $f(n)\in(0,1)$; the $(n+1)$-th digit of $f(n)$ is $d_n$, and that of $y$ is $y_n\ne d_n$.\
> The two expansions, neither ending in infinitely many $9$s, differ in one digit, so $y\ne f(n)$, a contradiction.\
> So $y$ is not a value of $f$, and $f$ is not a surjection. ∎

```lean
example : ¬ ∃ f : ℕ → ℝ, Function.Surjective f := by
  rintro ⟨f, hf⟩
  exact Cardinal.not_countable_real (hf.range_eq ▸ Set.countable_range f)
```

1. Let $f(0)=\tfrac12$, $f(1)=\tfrac59$, $f(2)=2.5$, $f(3)=\tfrac13$. Write down $d_0,d_1,d_2,d_3$ and the first four digits of $y$ after the decimal point.
2. If the rule is changed to "$y_n=0$ if $d_n=9$, and $y_n=9$ if $d_n\ne9$", the proof no longer works. Give a function $f:\mathbb N\to\mathbb R$ such that the $y$ built by this rule is a value of $f$, and check it.

- Hand in: your answers for 1; the function and your check for 2.
