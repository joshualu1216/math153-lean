# Week 13 In-class Practice

## 1.1

```lean
theorem map_one' (φ : MyHom G H) : φ.toFun 1 = 1 := by
  have h : φ.toFun 1 = φ.toFun 1 * φ.toFun 1 := by
    rw [← φ.map_mul, MyGroup.mul_one']
  calc φ.toFun 1 = 1 * φ.toFun 1 := (MyGroup.one_mul' _).symm
    _ = ((φ.toFun 1)⁻¹ * φ.toFun 1) * φ.toFun 1 := by rw [MyGroup.inv_mul']
    _ = (φ.toFun 1)⁻¹ * (φ.toFun 1 * φ.toFun 1) := MyGroup.assoc _ _ _
    _ = (φ.toFun 1)⁻¹ * φ.toFun 1 := by rw [← h]
    _ = 1 := MyGroup.inv_mul' _

theorem map_inv' (φ : MyHom G H) (a : G) : φ.toFun a⁻¹ = (φ.toFun a)⁻¹ := by
  have h : φ.toFun a⁻¹ * φ.toFun a = 1 := by
    rw [← φ.map_mul, MyGroup.inv_mul', map_one']
  calc φ.toFun a⁻¹ = φ.toFun a⁻¹ * 1 := (MyGroup.mul_one' _).symm
    _ = φ.toFun a⁻¹ * (φ.toFun a * (φ.toFun a)⁻¹) := by rw [MyGroup.mul_inv']
    _ = (φ.toFun a⁻¹ * φ.toFun a) * (φ.toFun a)⁻¹ := (MyGroup.assoc _ _ _).symm
    _ = 1 * (φ.toFun a)⁻¹ := by rw [h]
    _ = (φ.toFun a)⁻¹ := MyGroup.one_mul' _
```

**Claim.** $\varphi(1)=1$ 且 $\varphi(a^{-1})=\varphi(a)^{-1}$。

**Proof.**
先證 $\varphi(1)=1$。
$\varphi(1)=\varphi(1\cdot1)=\varphi(1)\varphi(1)$，記為 (∗)。
$\varphi(1)=1\cdot\varphi(1)$。
$1=\varphi(1)^{-1}\varphi(1)$，所以 $1\cdot\varphi(1)=(\varphi(1)^{-1}\varphi(1))\varphi(1)$。
由結合律，$(\varphi(1)^{-1}\varphi(1))\varphi(1)=\varphi(1)^{-1}(\varphi(1)\varphi(1))$。
由 (∗)，$\varphi(1)\varphi(1)=\varphi(1)$，所以 $\varphi(1)^{-1}(\varphi(1)\varphi(1))=\varphi(1)^{-1}\varphi(1)$。
最後 $\varphi(1)^{-1}\varphi(1)=1$。
所以 $\varphi(1)=1$。

再證 $\varphi(a^{-1})=\varphi(a)^{-1}$。
$\varphi(a^{-1})\varphi(a)=\varphi(a^{-1}a)=\varphi(1)=1$，記為 (∗∗)。
$\varphi(a^{-1})=\varphi(a^{-1})\cdot1$。
因為 $1=\varphi(a)\varphi(a)^{-1}$，所以 $\varphi(a^{-1})\cdot1=\varphi(a^{-1})(\varphi(a)\varphi(a)^{-1})$。
由結合律，$=(\varphi(a^{-1})\varphi(a))\varphi(a)^{-1}$。
由 (∗∗)，$=1\cdot\varphi(a)^{-1}=\varphi(a)^{-1}$。 ∎


## 1.2

```lean
def Image (φ : MyHom G H) : Type := {y : H // ∃ a, φ.toFun a = y}

instance (φ : MyHom G H) : MyGroup (Image φ) where
  mul y z := ⟨y.1 * z.1, by
    obtain ⟨a, ha⟩ := y.2
    obtain ⟨b, hb⟩ := z.2
    exact ⟨a * b, by rw [φ.map_mul, ha, hb]⟩⟩
  one := ⟨1, 1, map_one' φ⟩
  inv y := ⟨y.1⁻¹, by
    obtain ⟨a, ha⟩ := y.2
    exact ⟨a⁻¹, by rw [map_inv', ha]⟩⟩
  assoc := by
    intro a b c
    apply Subtype.ext
    exact MyGroup.assoc a.1 b.1 c.1
  one_mul' := by
    intro a
    apply Subtype.ext
    exact MyGroup.one_mul' a.1
  mul_one' := by
    intro a
    apply Subtype.ext
    exact MyGroup.mul_one' a.1
  inv_mul' := by
    intro a
    apply Subtype.ext
    exact MyGroup.inv_mul' a.1
  mul_inv' := by
    intro a
    apply Subtype.ext
    exact MyGroup.mul_inv' a.1
```

**Claim.** 像 $\varphi(G)$ 在 $H$ 的運算下是群。

**Proof.**
先證三個東西都在 $\varphi(G)$ 裡。
乘積：設 $y,z\in\varphi(G)$，取 $a,b$ 使 $\varphi(a)=y$、$\varphi(b)=z$。
則 $yz=\varphi(a)\varphi(b)=\varphi(ab)$，所以 $yz\in\varphi(G)$。
單位元：由 1.1，$1=\varphi(1)$，所以 $1\in\varphi(G)$。
反元素：設 $y=\varphi(a)$。
由 1.1，$y^{-1}=\varphi(a)^{-1}=\varphi(a^{-1})$，所以 $y^{-1}\in\varphi(G)$。

再檢查三條公理。
$\varphi(G)$ 的元素是 $H$ 的元素加上一個證明，所以兩個元素相等，當且僅當它們在 $H$ 裡相等。
運算、$1$、反元素都和 $H$ 的相同。
結合律：$(yz)w=y(zw)$ 在 $H$ 成立，所以在 $\varphi(G)$ 成立。
單位元：$1\cdot y=y$ 與 $y\cdot1=y$ 在 $H$ 成立，所以在 $\varphi(G)$ 成立。
反元素：$y^{-1}y=1$ 與 $yy^{-1}=1$ 在 $H$ 成立，所以在 $\varphi(G)$ 成立。 ∎


## 2

```lean
noncomputable instance (φ : MyHom G H) : MyGroup (Classes φ) where
  mul S T := toCls φ (rep S * rep T)
  one := toCls φ 1
  inv S := toCls φ (rep S)⁻¹
  assoc := by
    intro S T U
    show toCls φ (rep (toCls φ (rep S * rep T)) * rep U) =
      toCls φ (rep S * rep (toCls φ (rep T * rep U)))
    rw [toCls_eq_iff, φ.map_mul, φ.map_mul, toCls_rep, toCls_rep, φ.map_mul, φ.map_mul]
    exact MyGroup.assoc _ _ _
  one_mul' := by
    intro S
    show toCls φ (rep (toCls φ 1) * rep S) = S
    refine Eq.trans ?_ (rep_spec S).symm
    rw [toCls_eq_iff, φ.map_mul, toCls_rep, map_one', MyGroup.one_mul']
  mul_one' := by
    intro S
    show toCls φ (rep S * rep (toCls φ 1)) = S
    refine Eq.trans ?_ (rep_spec S).symm
    rw [toCls_eq_iff, φ.map_mul, toCls_rep, map_one', MyGroup.mul_one']
  inv_mul' := by
    intro S
    show toCls φ (rep (toCls φ (rep S)⁻¹) * rep S) = toCls φ 1
    rw [toCls_eq_iff, φ.map_mul, toCls_rep, map_inv', MyGroup.inv_mul', map_one']
  mul_inv' := by
    intro S
    show toCls φ (rep S * rep (toCls φ (rep S)⁻¹)) = toCls φ 1
    rw [toCls_eq_iff, φ.map_mul, toCls_rep, map_inv', MyGroup.mul_inv', map_one']
```

**Claim.** 類的集合在運算 $S\cdot T=[\,\mathrm{rep}\,S\cdot\mathrm{rep}\,T\,]$ 下是群，單位元是 $[1]$，$S$ 的反元素是 $[(\mathrm{rep}\,S)^{-1}]$。

用到三個事實：
(a) $[a]=[b]\iff\varphi(a)=\varphi(b)$。
(b) $\varphi(\mathrm{rep}[a])=\varphi(a)$。
(c) $S=[\mathrm{rep}\,S]$。
記 $r_S=\mathrm{rep}\,S$。
由 (a)，要證兩個類相等，只要證它們代表元的 $\varphi$ 值相等。

**Proof.**
結合律：要證 $(ST)U=S(TU)$。
$(ST)U=[\,\mathrm{rep}(ST)\cdot r_U\,]$，其中 $ST=[r_Sr_T]$。
$S(TU)=[\,r_S\cdot\mathrm{rep}(TU)\,]$，其中 $TU=[r_Tr_U]$。
由 (a)，只要證 $\varphi(\mathrm{rep}(ST)\cdot r_U)=\varphi(r_S\cdot\mathrm{rep}(TU))$。
左邊 $=\varphi(\mathrm{rep}[r_Sr_T])\,\varphi(r_U)$，因為 $\varphi$ 保持乘法。
由 (b)，$\varphi(\mathrm{rep}[r_Sr_T])=\varphi(r_Sr_T)=\varphi(r_S)\varphi(r_T)$。
所以左邊 $=(\varphi(r_S)\varphi(r_T))\varphi(r_U)$。
同理右邊 $=\varphi(r_S)(\varphi(r_T)\varphi(r_U))$。
由 $H$ 的結合律，兩邊相等。

單位元（左）：要證 $[1]\cdot S=S$。
由 (c)，$S=[r_S]$，所以只要證 $[\mathrm{rep}[1]\cdot r_S]=[r_S]$。
由 (a)，只要證 $\varphi(\mathrm{rep}[1]\cdot r_S)=\varphi(r_S)$。
左邊 $=\varphi(\mathrm{rep}[1])\varphi(r_S)$。
由 (b) 與 1.1，$\varphi(\mathrm{rep}[1])=\varphi(1)=1$。
所以左邊 $=1\cdot\varphi(r_S)=\varphi(r_S)$。

單位元（右）：要證 $S\cdot[1]=S$。
同理，只要證 $\varphi(r_S\cdot\mathrm{rep}[1])=\varphi(r_S)$。
左邊 $=\varphi(r_S)\varphi(\mathrm{rep}[1])=\varphi(r_S)\cdot1=\varphi(r_S)$。

反元素（左）：要證 $S^{-1}S=[1]$，其中 $S^{-1}=[r_S^{-1}]$。
由 (a)，只要證 $\varphi(\mathrm{rep}[r_S^{-1}]\cdot r_S)=\varphi(1)$。
左邊 $=\varphi(\mathrm{rep}[r_S^{-1}])\varphi(r_S)$。
由 (b)，$\varphi(\mathrm{rep}[r_S^{-1}])=\varphi(r_S^{-1})$。
由 1.1，$\varphi(r_S^{-1})=\varphi(r_S)^{-1}$。
所以左邊 $=\varphi(r_S)^{-1}\varphi(r_S)=1=\varphi(1)$。

反元素（右）：要證 $SS^{-1}=[1]$。
同理，只要證 $\varphi(r_S\cdot\mathrm{rep}[r_S^{-1}])=\varphi(1)$。
左邊 $=\varphi(r_S)\varphi(r_S)^{-1}=1=\varphi(1)$。 ∎


## 3

```lean
def injIso (φ : MyHom G H) (hφ : Function.Injective φ.toFun) : MyIso G (Image φ) where
  toFun a := ⟨φ.toFun a, a, rfl⟩
  map_mul := by
    intro a b
    apply Subtype.ext
    exact φ.map_mul a b
  bij := by
    constructor
    · intro a b h
      have h' : φ.toFun a = φ.toFun b := congrArg Subtype.val h
      exact hφ h'
    · intro y
      obtain ⟨a, ha⟩ := y.2
      exact ⟨a, Subtype.ext ha⟩
```

**Claim.** 若 $\varphi$ 是單射，則 $\Psi(a)=\varphi(a)$ 是 $G$ 到 $\varphi(G)$ 的同構。

**Proof.**
同態：要證 $\Psi(ab)=\Psi(a)\Psi(b)$。
$\varphi(G)$ 裡兩個元素相等，當且僅當它們在 $H$ 裡相等。
所以只要證 $\varphi(ab)=\varphi(a)\varphi(b)$。
這就是 $\varphi$ 是同態。

單射：設 $\Psi(a)=\Psi(b)$。
則 $\varphi(a)=\varphi(b)$。
因為 $\varphi$ 是單射，$a=b$。

滿射：設 $y\in\varphi(G)$。
由像的定義，有 $a$ 使 $\varphi(a)=y$。
所以 $\Psi(a)=y$。

三部分都成立，$\Psi$ 是同構，$G\cong\varphi(G)$。 ∎


## 4

```lean
noncomputable def firstIso (φ : MyHom G H) : MyIso (Classes φ) (Image φ) where
  toFun S := ⟨φ.toFun (rep S), rep S, rfl⟩
  map_mul := by
    intro S T
    apply Subtype.ext
    show φ.toFun (rep (toCls φ (rep S * rep T))) = φ.toFun (rep S) * φ.toFun (rep T)
    rw [toCls_rep, φ.map_mul]
  bij := by
    constructor
    · intro S T h
      have h' : φ.toFun (rep S) = φ.toFun (rep T) := congrArg Subtype.val h
      calc S = toCls φ (rep S) := rep_spec S
        _ = toCls φ (rep T) := (toCls_eq_iff φ _ _).mpr h'
        _ = T := (rep_spec T).symm
    · intro y
      obtain ⟨a, ha⟩ := y.2
      refine ⟨toCls φ a, Subtype.ext ?_⟩
      show φ.toFun (rep (toCls φ a)) = y.1
      rw [toCls_rep]
      exact ha
```

**Claim.** $\Psi(S)=\varphi(\mathrm{rep}\,S)$ 是類的群到 $\varphi(G)$ 的同構。

**Proof.**
同態：要證 $\Psi(ST)=\Psi(S)\Psi(T)$。
$\varphi(G)$ 裡兩個元素相等，當且僅當它們在 $H$ 裡相等。
所以只要證 $\varphi(\mathrm{rep}(ST))=\varphi(r_S)\varphi(r_T)$。
由定義 $ST=[r_Sr_T]$。
由 $\varphi(\mathrm{rep}[a])=\varphi(a)$，$\varphi(\mathrm{rep}[r_Sr_T])=\varphi(r_Sr_T)$。
因為 $\varphi$ 是同態，$\varphi(r_Sr_T)=\varphi(r_S)\varphi(r_T)$。

單射：設 $\Psi(S)=\Psi(T)$。
則 $\varphi(r_S)=\varphi(r_T)$。
由 $[a]=[b]\iff\varphi(a)=\varphi(b)$，得 $[r_S]=[r_T]$。
因為 $S=[r_S]$ 且 $T=[r_T]$，所以 $S=T$。

滿射：設 $y\in\varphi(G)$。
由像的定義，有 $a$ 使 $\varphi(a)=y$。
取類 $[a]$。
則 $\Psi([a])=\varphi(\mathrm{rep}[a])=\varphi(a)=y$。

三部分都成立，$\Psi$ 是同構。 ∎
