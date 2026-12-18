---
module: 9
title: Week 11 Student Handout
week: 11
audience: students
---

# Week 11 Student Handout: Relations

- Section 1, relations and their four properties: reflexive, symmetric, antisymmetric, transitive.
- Section 2, equivalence relations and classes: when two classes are equal, and why the classes form a partition.
- Section 3, partial orders and total orders: upper bounds and least upper bounds (sup).
- The easy exercises ask you to write Lean. The others give you a complete Lean proof; your job is to read it and write it as a proof in words.
- The exercises are handed out separately: the In-class Practice (done in class) and the Homework. Each comes with its own `.lean` file. Each exercise names the section of this handout it practises.
- Write proofs in words one step per line.

## 1. Relations and their four properties

- A **relation** $R$ from $A$ to $B$ is a subset of the product: $R\subseteq A\times B$. We write $a\,R\,b$ for $(a,b)\in R$.
- A function $f:A\to B$ is also a relation: its graph $\{(a,f(a))\mid a\in A\}\subseteq A\times B$. What makes it a function is that each $a$ is paired with exactly one $b$.
- Lean writes a relation as something that takes two elements and returns a proposition: `R : A → B → Prop`, and $a\,R\,b$ is `R a b`. This is the same thing as the set: $R$ corresponds to the set `{p : A × B | R p.1 p.2}`.
- From now on we look at relations on one set $A$ (that is, $A=B$).

| Property | Meaning | First step in words | Lean |
|---|---|---|---|
| reflexive | every $x$ has $x\,R\,x$ | "Let $x$ be arbitrary." | `∀ x, R x x` |
| symmetric | $x\,R\,y\Rightarrow y\,R\,x$ | "Suppose $x\,R\,y$." Goal: $y\,R\,x$ | `∀ x y, R x y → R y x` |
| antisymmetric | $x\,R\,y$ and $y\,R\,x\Rightarrow x=y$ | "Suppose $x\,R\,y$ and $y\,R\,x$." Goal: $x=y$ | `∀ x y, R x y → R y x → x = y` |
| transitive | $x\,R\,y$ and $y\,R\,z\Rightarrow x\,R\,z$ | "Suppose $x\,R\,y$ and $y\,R\,z$." Goal: $x\,R\,z$ | `∀ x y z, R x y → R y z → R x z` |

- Every property is a "for all". To refute one, a single counterexample is enough (the negation rules from Week 7).

### Example: divisibility

> **Claim.** Divisibility $a\mid b$ on the natural numbers is reflexive, antisymmetric and transitive, but not symmetric.

- Idea: transitivity multiplies the two witnesses. To refute symmetry, one counterexample is enough.

> **Proof.** Reflexive: $a=a\cdot1$.\
> Antisymmetric: suppose $a\mid b$ and $b\mid a$. For natural numbers, if $b\ne0$ then $a\mid b$ gives $a\le b$ (Week 4, Exercise 4); in the same way $b\le a$, so $a=b$. If $b=0$, then $0\mid a$ gives $a=0$.\
> Transitive: suppose $b=ak$ and $c=bl$. Then $c=a(kl)$, so $a\mid c$.\
> Not symmetric: $1\mid2$, but $2\nmid1$. ∎

```lean
example : ∀ a : ℕ, a ∣ a := by
  intro a
  exact dvd_refl a

example : ∀ a b : ℕ, a ∣ b → b ∣ a → a = b := by
  intro a b hab hba
  exact Nat.dvd_antisymm hab hba

example : ∀ a b c : ℕ, a ∣ b → b ∣ c → a ∣ c := by
  intro a b c hab hbc
  obtain ⟨k, hk⟩ := hab        -- hk : b = a * k
  obtain ⟨l, hl⟩ := hbc        -- hl : c = b * l
  use k * l                    -- goal: c = a * (k * l)
  rw [hl, hk]
  ring

example : ¬ ∀ a b : ℕ, a ∣ b → b ∣ a := by
  intro h
  have h21 := h 1 2 (one_dvd 2) -- h21 : 2 ∣ 1
  norm_num at h21
```

- `Nat.dvd_antisymm : a ∣ b → b ∣ a → a = b`, `dvd_refl a : a ∣ a`, `one_dvd a : 1 ∣ a`.
- Practise this section with Exercise 1 in the In-class Practice and Exercise 2 in the Homework.

## 2. Equivalence relations and classes

- An **equivalence relation** is reflexive, symmetric and transitive. We write $a\sim b$. Example: congruence $a\equiv b\pmod n$.
- Lean: `h : Equivalence r` packages the three properties. `h.refl a : r a a`; `h.symm : r a b → r b a`; `h.trans : r a b → r b c → r a c`.
- The **equivalence class** of $a$ is $[a]=\{x\mid x\sim a\}$: all elements equivalent to $a$. In Lean we define it ourselves:

```lean
def cls {α : Type} (r : α → α → Prop) (a : α) : Set α := {x | r x a}
```

### Example: when are two classes equal?

> **Claim.** Let $\sim$ be an equivalence relation. Then $[a]=[b]$ if and only if $a\sim b$.

- Idea: ($\Rightarrow$) $a$ itself is in $[a]$ (reflexivity), so it is in $[b]$ too. ($\Leftarrow$) Moving an element of $[a]$ into $[b]$ uses transitivity; the other direction first turns $a\sim b$ into $b\sim a$ by symmetry.

> **Proof.** ($\Rightarrow$) Suppose $[a]=[b]$. By reflexivity $a\sim a$, so $a\in[a]=[b]$, that is, $a\sim b$.\
> ($\Leftarrow$) Suppose $a\sim b$. Let $x$ be arbitrary.\
> If $x\in[a]$: $x\sim a$ and $a\sim b$, so $x\sim b$ by transitivity, and $x\in[b]$.\
> If $x\in[b]$: by symmetry $b\sim a$; from $x\sim b$ and $b\sim a$, transitivity gives $x\sim a$, so $x\in[a]$. ∎

```lean
theorem cls_eq_iff {α : Type} {r : α → α → Prop} (h : Equivalence r) (a b : α) :
    cls r a = cls r b ↔ r a b := by
  constructor
  · intro hab
    have ha : a ∈ cls r a := h.refl a  -- reflexivity
    rw [hab] at ha                     -- ha : a ∈ cls r b, which is r a b
    exact ha
  · intro hab
    ext x
    constructor
    · intro hx                         -- hx : r x a
      exact h.trans hx hab             -- transitivity
    · intro hx                         -- hx : r x b
      exact h.trans hx (h.symm hab)    -- symmetry, then transitivity
```

- `a ∈ cls r a` means `r a a` by definition, so `h.refl a` proves it directly.
- **Partition**: any two classes are either equal or disjoint, and every element belongs to some class (Exercise 3 in the In-class Practice). Conversely, a partition gives an equivalence relation: "in the same piece".
- Example: congruence modulo 4 splits $\mathbb Z$ into four classes $[0],[1],[2],[3]$: the numbers with remainder 0, 1, 2, 3 when divided by 4. The set of all classes is the **quotient**, written $\mathbb Z/4$.
- Practise this section with Exercise 3 in the In-class Practice and Exercise 4 in the Homework.

## 3. Partial orders and total orders

| | reflexive | antisymmetric | transitive | any two comparable | examples |
|---|---|---|---|---|---|
| **partial order** | ✓ | ✓ | ✓ | not necessarily | divisibility, inclusion $\subseteq$ of sets |
| **total order** | ✓ | ✓ | ✓ | ✓ | the order $\le$ on the real numbers |

- Two elements are **comparable** if $a\le b$ or $b\le a$. A total order is a partial order in which any two elements are comparable.
- Lean: `[PartialOrder α]` says `≤` on `α` is a partial order; `[LinearOrder α]` says `≤` is a total order.
  - Antisymmetry: `le_antisymm : a ≤ b → b ≤ a → a = b`.
  - The extra property of a total order: `le_total a b : a ≤ b ∨ b ≤ a`.
  - On `Set α`, `≤` is `⊆`.

### Example: inclusion is not a total order

> **Claim.** On the subsets of $\mathbb N$, $\{0\}$ and $\{1\}$ are not comparable: $\{0\}\not\subseteq\{1\}$ and $\{1\}\not\subseteq\{0\}$.

- Idea: to refute an inclusion, give an element that is in the left side and not in the right side.

> **Proof.** $0\in\{0\}$ but $0\notin\{1\}$, so $\{0\}\not\subseteq\{1\}$.\
> $1\in\{1\}$ but $1\notin\{0\}$, so $\{1\}\not\subseteq\{0\}$. ∎

```lean
example : ¬ ({0} : Set ℕ) ⊆ {1} := by
  intro h
  have h0 := h (Set.mem_singleton 0)  -- h0 : 0 ∈ {1}
  simp at h0

example : ¬ ({1} : Set ℕ) ⊆ {0} := by
  intro h
  have h1 := h (Set.mem_singleton 1)
  simp at h1
```

- Exercise 5 in the In-class Practice introduces upper bounds and the least upper bound (sup). Exercise 6 in the Homework compares the sup of two elements in a total order and in a partial order.

## Key points this week

- A relation is a subset of $A\times B$; Lean writes it as `R : A → B → Prop`.
- The four properties are all "for all": to prove one, take arbitrary elements; to refute one, give one counterexample.
- Equivalence relation = reflexive + symmetric + transitive. $[a]=[b]\iff a\sim b$, and the classes form a partition.
- Every function gives an equivalence relation whose classes are the preimages; every equivalence relation comes from the function $a\mapsto[a]$.
- Partial order = reflexive + antisymmetric + transitive; a total order adds "any two are comparable".
- A sup, if it exists, is unique (by antisymmetry), and it need not belong to the set.
- In a total order the sup of two elements is one of them; in a partial order it need not be (under $\subseteq$ it is the union).

**Next week**: review of Modules 7–9.
