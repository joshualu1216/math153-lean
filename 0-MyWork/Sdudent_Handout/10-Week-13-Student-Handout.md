---
module: 10
title: Week 13 Student Handout
week: 13
audience: students
---

# Week 13 Student Handout: Groups, Homomorphisms and the First Isomorphism Theorem

- Section 0, using an AI agent for Lean: from this week on, the agent writes the Lean; you read it and check it.
- Section 1, groups and homomorphisms: a homomorphism naturally builds two groups.
- Section 2, isomorphisms: what it means for two groups to be "really the same group".
- Section 3, the first isomorphism theorem: the two groups from Section 1 are really the same group.
- The exercises are handed out separately, in the In-class Practice. Each exercise names the section of this handout it practises.

## 0. Using an AI agent for Lean

- **Install**: download OpenCode Desktop from https://opencode.ai/download (`.exe` on Windows, `.dmg` on Mac) and install it like any other program. You do not need an account.
- **Open the course folder**: in OpenCode Desktop, open the course folder, the one that contains `lakefile.toml`. The agent works only inside this folder, and `import Mathlib` works only here.
- **Choose the model**: choose the model given in class.
- Write your instruction to the agent in this form, with the file name and the exercise number changed:

> Replace the `sorry`s in Exercise 1 of `10-Week-13-In-class-Practice.lean` with proofs. Do not change any part of the exercise that is already written. When you are done, check that the whole file has no errors.

- After the agent has changed the file, go back to VS Code and make three checks:
  1. **The exercise is unchanged**: the `theorem`, `instance` and `def` lines, and every part of the exercise that was already written, are exactly as before.
  2. **No errors and no `sorry`**: the file has no red underlines and no `declaration uses 'sorry'` warnings.
  3. **No hidden assumptions**: add a line `#print axioms name` at the end of the file. The Infoview may show only `does not depend on any axioms`, or some of `propext`, `Classical.choice`, `Quot.sound`.
- A proof counts only when all three checks pass. A proof of a changed exercise proves something else.

## 1. Groups and homomorphisms

### Groups

- Addition of integers and multiplication of nonzero real numbers look like two different operations, but they follow the same three rules: brackets can be moved freely, there is an element that changes nothing, and every element can be undone.
- A theorem proved from these three rules alone holds for every operation that follows them. So we take the three rules out on their own and give them a name.

> **Definition.** A **group** is a set $G$ with an operation $a\cdot b$ such that:
> 1. **Associativity**: $(ab)c=a(bc)$.
> 2. **Identity**: there is an element $1$ with $1\cdot a=a$ and $a\cdot 1=a$ for every $a$.
> 3. **Inverses**: every $a$ has an element $a^{-1}$ with $a^{-1}a=1$ and $aa^{-1}=1$.

| Set | Operation | Identity | Inverse of $a$ |
|---|---|---|---|
| integers | addition | $0$ | $-a$ |
| nonzero real numbers | multiplication | $1$ | $1/a$ |
| positive real numbers | multiplication | $1$ | $1/a$ |
| invertible $n\times n$ matrices | matrix multiplication | identity matrix | inverse matrix |
| remainders mod $n$, $\{0,1,\dots,n-1\}$ | add, then take the remainder | $0$ | $n-a$ ($0$ when $a=0$) |

- Not groups: the natural numbers under addition ($1$ has no inverse: no natural number $x$ has $x+1=0$); the integers under multiplication ($2$ has no inverse).
- Every operation in the table is independent of order ($ab=ba$), but the definition of a group does not require this. Matrix multiplication in general depends on the order.
- Lean: we define groups ourselves, and the fields are exactly the three axioms above.

```lean
class MyGroup (G : Type) extends Mul G, One G, Inv G where
  assoc : ∀ a b c : G, (a * b) * c = a * (b * c)
  one_mul' : ∀ a : G, 1 * a = a
  mul_one' : ∀ a : G, a * 1 = a
  inv_mul' : ∀ a : G, a⁻¹ * a = 1
  mul_inv' : ∀ a : G, a * a⁻¹ = 1
```

- `[MyGroup G]` says "$G$ is a group". The operation is written `*`, the identity `1`, the inverse `a⁻¹`. The axioms are used by name, for example `MyGroup.assoc a b c : (a * b) * c = a * (b * c)`.
- In Lean every group is written with multiplication; addition of integers is also written `*`, and you have to remember that it means addition.

### Homomorphisms

> **Definition.** Let $G$ and $H$ be groups. A function $\varphi:G\to H$ is a **homomorphism** if $\varphi(ab)=\varphi(a)\varphi(b)$ for all $a,b\in G$.

- In words: computing in $G$ and then sending the result over gives the same answer as sending the elements over and then computing in $H$.
- Examples:
  - $x\mapsto e^x$, from (real numbers, addition) to (positive real numbers, multiplication): $e^{x+y}=e^xe^y$.
  - $A\mapsto\det A$, from (invertible matrices, multiplication) to (nonzero real numbers, multiplication): $\det(AB)=\det A\det B$.
  - $a\mapsto$ (the remainder of $a$ mod $n$), from (integers, addition) to (remainders, add then take the remainder).
- Not a homomorphism: $x\mapsto x+1$, from (integers, addition) to (integers, addition): $(x+y)+1\ne(x+1)+(y+1)$.
- Lean:

```lean
structure MyHom (G H : Type) [MyGroup G] [MyGroup H] where
  toFun : G → H
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b
```

- `φ : MyHom G H` is a homomorphism; `φ.toFun a` is $\varphi(a)$; `φ.map_mul a b : φ.toFun (a * b) = φ.toFun a * φ.toFun b`.

### The two groups a homomorphism builds

- A homomorphism $\varphi:G\to H$ naturally gives two groups:
  1. The **image** $\varphi(G)=\{\varphi(a)\mid a\in G\}$: the elements of $H$ that are hit (Exercise 1 in the In-class Practice).
  2. The **classes**: from Week 11, $a\sim b\iff\varphi(a)=\varphi(b)$ is an equivalence relation, and it splits $G$ into classes $[a]=\{x\mid\varphi(x)=\varphi(a)\}$. These classes can be multiplied, and they form a group (Exercise 2 in the In-class Practice).

## 2. Isomorphisms

> **Definition.** An **isomorphism** $\Psi:G\to H$ is a homomorphism that is a one-to-one correspondence (injective and surjective). If there is one, $G$ and $H$ are **isomorphic**, written $G\cong H$.

- $\Psi$ pairs every element of $G$ with one element of $H$, with no repeats and nothing left out; and a product in $G$ is paired with the corresponding product in $H$. So if you take the multiplication table of $G$ and replace each element by its partner, you get the multiplication table of $H$.
- A property stated only with the group axioms and the operation holds in both of two isomorphic groups or in neither. For example, if one group's operation is independent of order, so is the other's.
- Example: $x\mapsto e^x$ is an isomorphism from (real numbers, addition) to (positive real numbers, multiplication): it is a homomorphism, and it has the inverse function $\ln$.
- Lean:

```lean
structure MyIso (G H : Type) [MyGroup G] [MyGroup H] extends MyHom G H where
  bij : Function.Bijective toFun
```

- For `e : MyIso G H`, `e.map_mul` is the homomorphism property; `e.bij.1` is injectivity and `e.bij.2` is surjectivity.
- Practise this section with Exercise 3 in the In-class Practice.

## 3. The first isomorphism theorem

- Section 1: a homomorphism $\varphi:G\to H$ builds two groups, the image $\varphi(G)$ and the group of classes.
- Exercise 3 in the In-class Practice: when $\varphi$ is injective, $G$ itself is isomorphic to $\varphi(G)$.
- When $\varphi$ is not injective, different elements can have the same image, so $a\mapsto\varphi(a)$ is not a one-to-one correspondence. Putting elements with the same image into one class, each class corresponds to exactly one image.
- So we use classes instead: define $\Psi([a])=\varphi(a)$, sending the class $[a]$ to the image of $a$.

> **Theorem (first isomorphism theorem).** Let $\varphi:G\to H$ be a homomorphism. Then $\Psi([a])=\varphi(a)$ is an isomorphism from the group of classes to $\varphi(G)$.

- Examples:
  - Integers → remainders mod $n$: the classes are the congruence classes from Week 11. The group of congruence classes is isomorphic to the group of remainders.
  - Differentiation $f\mapsto f'$ (addition of functions): $f'=g'$ exactly when $f-g$ is constant, so a class is all functions that differ by a constant. The $+C$ in the indefinite integral $\int f\,dx=F+C$ describes such a class.
  - Linear algebra: a class of a linear transformation $T$ is the set of vectors where $T$ takes the same value; the space of classes is isomorphic to the range of $T$.
- Prove the theorem in Exercise 4 in the In-class Practice.

## Key points this week

- From this week on, the agent writes the Lean; you make the three checks (exercise unchanged, no errors and no `sorry`, only the standard axioms) and read the proof.
- Group: associativity, identity, inverses. Homomorphism: $\varphi(ab)=\varphi(a)\varphi(b)$. Isomorphism: a homomorphism that is a one-to-one correspondence.
- A homomorphism sends $1$ to $1$ and inverses to inverses.
- A homomorphism builds two groups: the image $\varphi(G)$, and the group of classes (with $[a][b]=[ab]$).
- First isomorphism theorem: these two groups are isomorphic, by $[a]\mapsto\varphi(a)$.
