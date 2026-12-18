---
module: 8
title: Week 10 Homework
week: 10
audience: students
---

# Week 10 Homework

The Week 10 exercises that we do not do in class. Exercises 1, 3 and 5 are in the [Week 10 In-class Practice](08-Week-10-In-class-Practice.md). Each exercise names the section of the [Week 10 Student Handout](08-Week-10-Student-Handout.md) it practises. All exercises are also in `08-Week-10-Exercises.lean`.

Every exercise here gives you the Lean proof. Read it, then write the proof in words, one step per line. Proofs in words may be in Chinese or English. See "Reading a Lean proof" in Section 1 of the handout.

Hand in one `.md` file. Label each answer with its number (`2`, `4.1`, `6.3`, and so on).

---

## Exercise 2: When intersection equals union

*Handout section: 1. A set is a proposition, "Reading a Lean proof"*

Prove: $A\cap B=A\cup B$ if and only if $A=B$. Read the Lean proof below and write it as a proof in words.

```lean
example {α : Type} (A B : Set α) : A ∩ B = A ∪ B ↔ A = B := by
  constructor
  · intro h
    ext x
    constructor
    · intro hA
      have hx : x ∈ A ∪ B := Or.inl hA
      rw [← h] at hx
      exact hx.2
    · intro hB
      have hx : x ∈ A ∪ B := Or.inr hB
      rw [← h] at hx
      exact hx.1
  · intro h
    rw [h]
    simp
```

---

## Exercise 4: De Morgan for infinitely many sets; products and differences

*Handout section: 2. Set operations*

Read the two Lean proofs below and write each as a proof in words.

**4.1** De Morgan's law for infinitely many sets: the complement of the intersection of the sets $A_i$ is the union of their complements, $\left(\bigcap_i A_i\right)^c=\bigcup_i A_i^c$.

**4.2** $A\times(B\setminus C)=(A\times B)\setminus(A\times C)$.

- `A i` is the set $A_i$; `i` runs over an index set `ι`, which may be infinite.
- `A ×ˢ B` is the Cartesian product $A\times B$. Its elements are pairs $(a,b)$.

```lean
example {α ι : Type} (A : ι → Set α) : (⋂ i, A i)ᶜ = ⋃ i, (A i)ᶜ := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion]
  constructor
  · intro h
    by_contra hne
    apply h
    intro i
    by_contra hi
    exact hne ⟨i, hi⟩
  · intro ⟨i, hi⟩ hall
    exact hi (hall i)

example {α β : Type} (A : Set α) (B C : Set β) : A ×ˢ (B \ C) = (A ×ˢ B) \ (A ×ˢ C) := by
  ext ⟨a, b⟩
  simp only [Set.mem_prod, Set.mem_sdiff]
  constructor
  · intro ⟨ha, hb, hc⟩
    exact ⟨⟨ha, hb⟩, fun h => hc h.2⟩
  · intro ⟨⟨ha, hb⟩, hn⟩
    exact ⟨ha, hb, fun hc => hn ⟨ha, hc⟩⟩
```

---

## Exercise 6: The integers are countable

*Handout section: 3. Power sets and countability*

**6.1** Compute $\mathrm{zigzag}(0),\ldots,\mathrm{zigzag}(6)$. Which $n$ is sent to $-3$?

**6.2** Write a proof in words that zigzag is a bijection from $\mathbb N$ to $\mathbb Z$.

**6.3** The function unzigzag below is the inverse of zigzag. Write its formula in two cases ($z\ge1$ and $z\le0$), then prove in words: $\mathrm{unzigzag}(\mathrm{zigzag}(n))=n$ for every $n\in\mathbb N$.

- `n / 2` is division of natural numbers, dropping the remainder: $7/2=3$. `n % 2` is the remainder after dividing by 2.
- `Int.eq_nat_or_neg z : ∃ k : ℕ, z = k ∨ z = -k`.
- `omega` does the arithmetic with $+$, $-$ and inequalities on $\mathbb N$ and $\mathbb Z$.
- `z.toNat` turns an integer $z\ge0$ into the same natural number.
- `#eval zigzag 5` shows a value.

```lean
def zigzag (n : ℕ) : ℤ :=
  if n % 2 = 0
    then -(n / 2 : ℤ)
  else
    n / 2 + 1

example : Function.Bijective zigzag := by
  constructor
  · intro a b h
    by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;> simp [zigzag, ha, hb] at h <;> omega
  · intro z
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg z
    · by_cases hk0 : k = 0
      · use 0
        simp [zigzag, hk, hk0]
      · use 2 * k - 1
        have h1 : (2 * k - 1) % 2 = 1 := by omega
        simp [zigzag, h1, hk]
        omega
    · use 2 * k
      simp [zigzag, hk]

def unzigzag (z : ℤ) : ℕ :=
  if 1 ≤ z
    then (2 * z - 1).toNat
  else
    (-2 * z).toNat
```
