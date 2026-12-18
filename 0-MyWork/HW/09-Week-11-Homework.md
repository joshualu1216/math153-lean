---
module: 9
title: Week 11 Homework
week: 11
audience: students
---

# Week 11 Homework

The Week 11 exercises that we do not do in class. Exercises 1, 3 and 5 are in the [Week 11 In-class Practice](09-Week-11-In-class-Practice.md). Each exercise names the section of the [Week 11 Student Handout](09-Week-11-Student-Handout.md) it practises. The Lean for all three exercises is in `09-Week-11-Homework.lean`.

Exercise 4.1 asks for a proof in words and Lean. Every other exercise gives you the Lean; read it, then write the proof in words. Proofs in words may be in Chinese or English; write them one step per line.

Hand in one `.md` file. Label each answer with its number (`2`, `4.1`, `6.2`, and so on). Put your Lean code in a code block that starts with ` ```lean `.

---

## Exercise 2: Circular relations

*Handout section: 1. Relations and their four properties*

A relation that is reflexive, symmetric and transitive (an "equivalence relation", Section 2 of the handout) can also be described by another set of properties: reflexive and **circular**. Circular means: $x\,R\,y$ and $y\,R\,z\Rightarrow z\,R\,x$.

Prove: $R$ is reflexive, symmetric and transitive if and only if $R$ is reflexive and circular. Read the proof below and write it as a proof in words.

- `hsymm x z hxz : r z x`; `hcirc x x y (hrefl x) hxy : r y x`.

```lean
example {α : Type} (r : α → α → Prop) :
    ((∀ x, r x x) ∧ (∀ x y, r x y → r y x) ∧ (∀ x y z, r x y → r y z → r x z)) ↔
    ((∀ x, r x x) ∧ (∀ x y z, r x y → r y z → r z x)) := by
  constructor
  · intro ⟨hrefl, hsymm, htrans⟩
    constructor
    · exact hrefl
    · intro x y z hxy hyz
      have hxz := htrans x y z hxy hyz
      exact hsymm x z hxz
  · intro ⟨hrefl, hcirc⟩
    have hsymm : ∀ x y, r x y → r y x := by
      intro x y hxy
      exact hcirc x x y (hrefl x) hxy
    constructor
    · exact hrefl
    constructor
    · exact hsymm
    · intro x y z hxy hyz
      have hzx := hcirc x y z hxy hyz
      exact hsymm z x hzx
```

---

## Exercise 4: Every function gives an equivalence relation

*Handout section: 2. Equivalence relations and classes*

Let $f:A\to B$, and define $a\sim b$ to mean $f(a)=f(b)$. In Lean this relation is `SameImage f`. The definition `cls` and the theorem `cls_eq_iff` are from the handout.

**4.1** Prove that $\sim$ is an equivalence relation. Write the proof in words, then replace the three `sorry`s with Lean.

**4.2** Prove that $[a]=f^{-1}(\{f(a)\})$: the classes are the preimages. Read the proof below and write it as a proof in words.

**4.3** Every equivalence relation arises this way. Prove: if $\sim$ is an equivalence relation and $f(a)=[a]$, then $a\sim b\iff f(a)=f(b)$. Proof in words only.

- `constructor` splits `Equivalence` into three goals: reflexive, symmetric, transitive.
- Facts about equality: `rfl : a = a`; `h.symm : b = a` for `h : a = b`; `h1.trans h2 : a = c` for `h1 : a = b` and `h2 : b = c`.
- `x ∈ f ⁻¹' S` means `f x ∈ S` (`Set.mem_preimage`); `y ∈ {c}` means `y = c` (`Set.mem_singleton_iff`).

```lean
def SameImage {α β : Type} (f : α → β) (a b : α) : Prop := f a = f b

example {α β : Type} (f : α → β) : Equivalence (SameImage f) := by
  constructor
  · sorry
  · sorry
  · sorry

example {α β : Type} (f : α → β) (a : α) : cls (SameImage f) a = f ⁻¹' {f a} := by
  ext x
  constructor
  . intro h
    simp [cls, SameImage] at h
    simp [Set.mem_preimage]
    exact h
  . intro h
    simp [Set.mem_preimage] at h
    simp [cls, SameImage]
    exact h
```

---

## Exercise 6: The sup of two elements

*Handout section: 3. Partial orders and total orders*

`UpperBound` and `LeastUpper` are from Exercise 5 in the In-class Practice. Read the two proofs below and write each as a proof in words.

**6.1** In a total order, $\{a,b\}$ has a sup, and it is $a$ or $b$.

**6.2** Under $\subseteq$, the sup of $\{A,B\}$ is $A\cup B$. So in a partial order the sup of two elements need not be one of them.

- `le_total a b : a ≤ b ∨ b ≤ a` (total orders only). `le_of_eq : a = b → a ≤ b`.
- `x ∈ {a, b}` means `x = a ∨ x = b` (`Set.mem_insert_iff`, `Set.mem_singleton_iff`).
- `Set.subset_union_left : A ⊆ A ∪ B`, `Set.subset_union_right : B ⊆ A ∪ B`, `Set.union_subset : A ⊆ C → B ⊆ C → A ∪ B ⊆ C`.

```lean
example {α : Type} [LinearOrder α] (a b : α) : LeastUpper {a, b} a ∨ LeastUpper {a, b} b := by
  obtain h | h := le_total a b
  · right
    constructor
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      obtain hxa | hxb := hx
      · rw [hxa]
        exact h
      · exact le_of_eq hxb
    · intro c hc
      exact hc b (by simp)
  · left
    constructor
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      obtain hxa | hxb := hx
      · exact le_of_eq hxa
      · rw [hxb]
        exact h
    · intro c hc
      exact hc a (by simp)

example {α : Type} (A B : Set α) : LeastUpper ({A, B} : Set (Set α)) (A ∪ B) := by
  constructor
  · intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    obtain hXA | hXB := hX
    · rw [hXA]
      exact Set.subset_union_left
    · rw [hXB]
      exact Set.subset_union_right
  · intro C hC
    exact Set.union_subset (hC A (by simp)) (hC B (by simp))
```

- The same thing happens for divisibility on $\mathbb N$: the sup of $\{a,b\}$ is $\mathrm{lcm}(a,b)$. A partial order in which any two elements have a sup is called a **lattice**.
