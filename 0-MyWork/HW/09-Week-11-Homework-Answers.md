
## 2

**Claim.** $R$ 是自反、對稱、遞移 $\iff$ $R$ 是自反且循環。

**Proof.**
($\Rightarrow$) 假設 $R$ 自反、對稱、遞移。
自反性已在假設中，不需再證。
要證循環：設 $x\,R\,y$ 且 $y\,R\,z$。
由遞移性，得 $x\,R\,z$。
由對稱性，得 $z\,R\,x$。

($\Leftarrow$) 假設 $R$ 自反且循環。
自反性已在假設中。
先證對稱：設 $x\,R\,y$。
由自反性，$x\,R\,x$。
對 $x\,R\,x$ 與 $x\,R\,y$ 使用循環性（取 $x,x,y$），得 $y\,R\,x$。
再證遞移：設 $x\,R\,y$ 且 $y\,R\,z$。
由循環性，得 $z\,R\,x$。
由剛證好的對稱性，得 $x\,R\,z$。 ∎

## 4.1

**Claim.** $a\sim b \iff f(a)=f(b)$ 是等價關係。

**Proof.**
自反：令 $a$ 任意。$f(a)=f(a)$，所以 $a\sim a$。
對稱：設 $a\sim b$，即 $f(a)=f(b)$。
由等式對稱，$f(b)=f(a)$，所以 $b\sim a$。
遞移：設 $a\sim b$ 且 $b\sim c$，即 $f(a)=f(b)$ 且 $f(b)=f(c)$。
由等式遞移，$f(a)=f(c)$，所以 $a\sim c$。 ∎

```lean
def SameImage {α β : Type} (f : α → β) (a b : α) : Prop := f a = f b

example {α β : Type} (f : α → β) : Equivalence (SameImage f) := by
  constructor
  · intro a
    show f a = f a
    exact rfl
  · intro a b h
    have h' : f a = f b := h
    show f b = f a
    exact h'.symm
  · intro a b c hab hbc
    have hab' : f a = f b := hab
    have hbc' : f b = f c := hbc
    show f a = f c
    exact hab'.trans hbc'
```


## 4.2

**Claim.** $[a]=f^{-1}(\{f(a)\})$。

**Proof.**
要證兩個集合相等，令 $x$ 任意，證 $x\in[a]\iff x\in f^{-1}(\{f(a)\})$。
($\Rightarrow$) 設 $x\in[a]$。
由類的定義，$x\sim a$，即 $f(x)=f(a)$。
所以 $f(x)\in\{f(a)\}$，也就是 $x\in f^{-1}(\{f(a)\})$。
($\Leftarrow$) 設 $x\in f^{-1}(\{f(a)\})$。
則 $f(x)\in\{f(a)\}$，即 $f(x)=f(a)$。
所以 $x\sim a$，也就是 $x\in[a]$。 ∎


## 4.3

**Claim.** 設 $\sim$ 是等價關係，$f(a)=[a]$。則 $a\sim b\iff f(a)=f(b)$。

**Proof.**
由 $f$ 的定義，$f(a)=f(b)$ 等於 $[a]=[b]$。
由講義的定理（$\sim$ 是等價關係時 $[a]=[b]\iff a\sim b$），$[a]=[b]$ 等價於 $a\sim b$。
所以 $a\sim b\iff [a]=[b]\iff f(a)=f(b)$。 ∎


## 6.1

**Claim.** 在全序中，$\{a,b\}$ 有 sup，而且是 $a$ 或 $b$。

（上界：$u$ 是上界表示對所有 $x\in S$ 有 $x\le u$。最小上界：$u$ 是上界，且對每個上界 $c$ 有 $u\le c$。）

**Proof.**
因為是全序，$a\le b$ 或 $b\le a$。

情況一：$a\le b$。我們證 $b$ 是 $\{a,b\}$ 的最小上界。
上界：設 $x\in\{a,b\}$，則 $x=a$ 或 $x=b$。
若 $x=a$，由假設 $a\le b$。
若 $x=b$，由自反性 $b\le b$。
最小：設 $c$ 是 $\{a,b\}$ 的上界。
因為 $b\in\{a,b\}$，所以 $b\le c$。

情況二：$b\le a$。我們證 $a$ 是 $\{a,b\}$ 的最小上界。
上界：設 $x\in\{a,b\}$，則 $x=a$ 或 $x=b$。
若 $x=a$，由自反性 $a\le a$。
若 $x=b$，由假設 $b\le a$。
最小：設 $c$ 是 $\{a,b\}$ 的上界。
因為 $a\in\{a,b\}$，所以 $a\le c$。

兩種情況下，sup 都是 $a$ 或 $b$。 ∎


## 6.2

**Claim.** 在 $\subseteq$ 之下，$\{A,B\}$ 的 sup 是 $A\cup B$。

**Proof.**
上界：設 $X\in\{A,B\}$，則 $X=A$ 或 $X=B$。
若 $X=A$，則 $A\subseteq A\cup B$。
若 $X=B$，則 $B\subseteq A\cup B$。
最小：設 $C$ 是 $\{A,B\}$ 的上界。
因為 $A\in\{A,B\}$，所以 $A\subseteq C$。
因為 $B\in\{A,B\}$，所以 $B\subseteq C$。
要證 $A\cup B\subseteq C$：令 $x\in A\cup B$。
若 $x\in A$，由 $A\subseteq C$ 得 $x\in C$。
若 $x\in B$，由 $B\subseteq C$ 得 $x\in C$。
所以 $A\cup B\subseteq C$。

因此 $A\cup B$ 是 $\{A,B\}$ 的 sup。
例如 $A=\{0\}$、$B=\{1\}$，則 sup 是 $\{0,1\}$，它既不是 $A$ 也不是 $B$。
所以在偏序中，兩個元素的 sup 不一定是其中之一。 
