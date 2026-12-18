# Week 14 In-class Practice

## 1

**手算。**
$A=\begin{pmatrix}1&2\\3&4\end{pmatrix}$，$B=\begin{pmatrix}0&1\\1&0\end{pmatrix}$。

$AB=\begin{pmatrix}1\cdot0+2\cdot1&1\cdot1+2\cdot0\\3\cdot0+4\cdot1&3\cdot1+4\cdot0\end{pmatrix}=\begin{pmatrix}2&1\\4&3\end{pmatrix}$。

$BA=\begin{pmatrix}0\cdot1+1\cdot3&0\cdot2+1\cdot4\\1\cdot1+0\cdot3&1\cdot2+0\cdot4\end{pmatrix}=\begin{pmatrix}3&4\\1&2\end{pmatrix}$。

$\operatorname{tr}(AB)=2+3=5$。

$\det(BA)=3\cdot2-4\cdot1=2$。

```lean
theorem ex1_AB : A * B = !![2, 1; 4, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]

theorem ex1_BA : B * A = !![3, 4; 1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]

theorem ex1_trAB : trace (A * B) = 5 := by
  rw [ex1_AB]
  simp [Matrix.trace, Fin.sum_univ_two]
  norm_num

theorem ex1_detBA : det (B * A) = 2 := by
  rw [ex1_BA, Matrix.det_fin_two_of]
  norm_num
```

```
'ex1_AB' depends on axioms: [propext, Classical.choice, Quot.sound]
'ex1_BA' depends on axioms: [propext, Classical.choice, Quot.sound]
'ex1_trAB' depends on axioms: [propext, Classical.choice, Quot.sound]
'ex1_detBA' depends on axioms: [propext, Classical.choice, Quot.sound]
```

四個 `theorem` 的語句只把原本的 `0` 換成手算結果，`A`、`B` 的 `def` 沒有改。


## 2

**手算。**
$M=\begin{pmatrix}1&1\\0&2\end{pmatrix}$。

$M^2=\begin{pmatrix}1&1\\0&2\end{pmatrix}\begin{pmatrix}1&1\\0&2\end{pmatrix}=\begin{pmatrix}1&3\\0&4\end{pmatrix}$。

$M^3=M^2M=\begin{pmatrix}1&3\\0&4\end{pmatrix}\begin{pmatrix}1&1\\0&2\end{pmatrix}=\begin{pmatrix}1&7\\0&8\end{pmatrix}$。

$M^4=M^3M=\begin{pmatrix}1&7\\0&8\end{pmatrix}\begin{pmatrix}1&1\\0&2\end{pmatrix}=\begin{pmatrix}1&15\\0&16\end{pmatrix}$。

右上角是 $3,7,15$，即 $2^2-1,\ 2^3-1,\ 2^4-1$；右下角是 $4,8,16$，即 $2^n$。

**猜測。** 對所有自然數 $n$（包含 $n=0$，此時 $M^0=I$）：
$$M^n=\begin{pmatrix}1&2^n-1\\0&2^n\end{pmatrix}.$$

最後成立的公式就是上面這個，Lean 證明了它（不是它的否定）。

```lean
theorem ex2_Mpow : ∀ n : ℕ, M ^ n = !![1, 2 ^ n - 1; 0, 2 ^ n] := by
  intro n
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
```

```
'ex2_Mpow' depends on axioms: [propext, Classical.choice, Quot.sound]
```


## 3

### 3.1

**答：對。** 對每個 $C$，$W_1=\{X\mid XC=CX\}$ 是子空間。

```lean
theorem ex3_1 : ∀ C : Matrix (Fin 2) (Fin 2) ℝ,
    IsSubspace {X : Matrix (Fin 2) (Fin 2) ℝ | X * C = C * X} := by
  intro C
  refine ⟨?_, ?_, ?_⟩
  · simp
  · intro x hx y hy
    simp only [Set.mem_ofPred_eq] at *
    rw [add_mul, mul_add, hx, hy]
  · intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_mul_assoc, mul_smul_comm, hx]
```

```
'ex3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Proof.** 固定 $C$。
(1) $0\in W_1$：$0\cdot C=0=C\cdot0$。
(2) 設 $X,Y\in W_1$，即 $XC=CX$、$YC=CY$。
則 $(X+Y)C=XC+YC=CX+CY=C(X+Y)$，所以 $X+Y\in W_1$。
(3) 設 $c\in\mathbb R$、$X\in W_1$。
則 $(cX)C=c(XC)=c(CX)=C(cX)$，所以 $cX\in W_1$。
三個條件都成立，$W_1$ 是子空間。 ∎

### 3.2

**答：錯。** $W_2=\{X\mid X^2=X\}$ 不是子空間。

```lean
theorem ex3_2 : ¬ IsSubspace {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = X} := by
  intro h
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ {X : Matrix (Fin 2) (Fin 2) ℝ | X ^ 2 = X} := by
    simp
  have h2 := h.2.1 1 h1 1 h1
  simp only [Set.mem_ofPred_eq] at h2
  have h3 := congrFun (congrFun h2 0) 0
  simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two] at h3
```

```
'ex3_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**反例（手算檢查）。** 失敗的條件是 (2)，加法封閉。
取 $X=Y=I=\begin{pmatrix}1&0\\0&1\end{pmatrix}$。
$I^2=I$，所以 $X,Y\in W_2$。
但 $X+Y=2I=\begin{pmatrix}2&0\\0&2\end{pmatrix}$，而
$$(2I)^2=\begin{pmatrix}4&0\\0&4\end{pmatrix}\neq\begin{pmatrix}2&0\\0&2\end{pmatrix}=2I,$$
所以 $X+Y\notin W_2$。
（同一個例子也使條件 (3) 失敗：$c=2$、$X=I$ 時 $cX=2I\notin W_2$。）


## 4

### 4.1

**答：對。** 對所有自然數 $n$ 與所有 $n\times n$ 實矩陣 $X,Y$，$\operatorname{tr}(XY)=\operatorname{tr}(YX)$。

```lean
theorem ex4_1 : ∀ (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℝ), trace (X * Y) = trace (Y * X) := by
  intro n X Y
  exact Matrix.trace_mul_comm X Y
```

```
'ex4_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.2

**答：錯。** 「對所有 $2\times2$ 實矩陣 $X,Y$，若 $XY=0$ 則 $YX=0$」不成立。

```lean
theorem ex4_2 : ¬ ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y = 0 → Y * X = 0 := by
  intro h
  have h1 := h !![0, 1; 0, 0] !![1, 0; 0, 0] (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have h2 := congrFun (congrFun h1 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h2
```

```
'ex4_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**反例（手算檢查）。** 取 $X=\begin{pmatrix}0&1\\0&0\end{pmatrix}$，$Y=\begin{pmatrix}1&0\\0&0\end{pmatrix}$。

$XY=\begin{pmatrix}0\cdot1+1\cdot0&0\cdot0+1\cdot0\\0\cdot1+0\cdot0&0\cdot0+0\cdot0\end{pmatrix}=\begin{pmatrix}0&0\\0&0\end{pmatrix}=0$。

$YX=\begin{pmatrix}1\cdot0+0\cdot0&1\cdot1+0\cdot0\\0\cdot0+0\cdot0&0\cdot1+0\cdot0\end{pmatrix}=\begin{pmatrix}0&1\\0&0\end{pmatrix}\neq0$。

所以 $XY=0$ 但 $YX\neq0$。
