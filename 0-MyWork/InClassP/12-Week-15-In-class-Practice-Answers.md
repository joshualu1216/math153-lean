# Week 15 In-class Practice

## 1

**(1)** 設 $f,g:\mathbb R\to\mathbb R$，$a,L,M\in\mathbb R$。若當 $x\to a$（$x\ne a$）時 $f(x)\to L$，且當 $x\to a$（$x\ne a$）時 $g(x)\to M$，則當 $x\to a$（$x\ne a$）時 $f(x)+g(x)\to L+M$。

**(2)** 當 $x\to+\infty$ 時，$\dfrac1x\to0$。

**(3)** 當 $x$ 從右邊趨近 $0$（$x\to0^+$）時，$\dfrac1x\to+\infty$。

**(4)** 設 $f,g:\mathbb R\to\mathbb R$，$a,f',g'\in\mathbb R$。若 $f$ 在 $a$ 的導數為 $f'$，$g$ 在 $a$ 的導數為 $g'$，則 $x\mapsto f(x)g(x)$ 在 $a$ 的導數為 $f'\,g(a)+f(a)\,g'$。

**(5)** 設 $f,g:\mathbb R\to\mathbb R$，$a,f',g'\in\mathbb R$。若 $f$ 在 $a$ 的導數為 $f'$，且 $g$ 在 $f(a)$ 的導數為 $g'$，則 $x\mapsto g(f(x))$ 在 $a$ 的導數為 $g'\cdot f'$。

**(6)** 設 $f:\mathbb R\to\mathbb R$，$a\le b$。若 $f$ 在 $[a,b]$ 上連續，則 $[f(a),f(b)]\subseteq f([a,b])$；即 $f(a)$ 與 $f(b)$ 之間的每個值都會被 $f$ 在 $[a,b]$ 內取到（中間值定理）。

**(7)** 設 $f:\mathbb R\to\mathbb R$，$a\le b$。若 $f$ 在 $[a,b]$ 上連續，則存在 $c\in[a,b]$，使得對所有 $x\in[a,b]$ 都有 $f(x)\le f(c)$（極值定理：閉區間上的連續函數有最大值）。

**(8)** 設 $f:\mathbb R\to\mathbb R$，$a<b$。若 $f$ 在 $[a,b]$ 上連續，且在 $(a,b)$ 上可微，則存在 $c\in(a,b)$，使得 $f'(c)=\dfrac{f(b)-f(a)}{b-a}$（均值定理）。

**(9)** 設 $f:\mathbb R\to\mathbb R$ 連續，$a,b\in\mathbb R$。則函數 $x\mapsto\int_a^x f(t)\,dt$ 在 $b$ 的導數等於 $f(b)$（微積分基本定理：先積分再微分）。

**(10)** 設 $F,f:\mathbb R\to\mathbb R$，$a,b\in\mathbb R$。若對所有介於 $a,b$ 之間（含端點）的 $x$ 都有 $F'(x)=f(x)$，且 $f$ 在 $a,b$ 之間可積，則 $\displaystyle\int_a^b f(x)\,dx=F(b)-F(a)$（牛頓–萊布尼茲公式）。


## 2

### 2.1

$-\tfrac68$ 化為最簡分數是 $-\tfrac34$，所以 $p=-3,\ r=4$。

- $a(-\tfrac68)=(-3,4)$。
- $u(-3)=-2\cdot(-3)=6$（因 $-3\le0$），所以 $b(-3,4)=(6,4)$。
- $c(6,4)=2^6(2\cdot4+1)=64\cdot9=576$。

$$c(b(a(-\tfrac68)))=576.$$

### 2.2

**證明。** 假設存在 $q\in\mathbb Q$ 使 $c(b(a(q)))=1$。設 $a(q)=(p,r)$，則 $b(a(q))=(u(p),r)$，且 $r\ge1$。

於是 $2^{u(p)}(2r+1)=1$。因 $2r+1\ge3>1$ 且 $2^{u(p)}\ge1$，乘積至少是 $3$，不可能等於 $1$。矛盾。

（或：$2^m(2n+1)=1$ 要求 $2n+1=1$，故 $n=0$；但這裡 $n=r\ge1$。）

所以 $1$ 不是 $c\circ b\circ a$ 的值，$c\circ b\circ a$ 不是滿射，因此不是雙射。 ∎


## 3

$g(11)$：$11+1=12=2^2\cdot3=2^2(2\cdot1+1)$，所以 $m=2,\ j=1$。

$$g(11)=f_2(1)=\frac{1}{2+1}=\frac13.$$

找 $g(k)=\tfrac23$：需要 $f_m(j)=\tfrac{j}{m+1}=\tfrac23$。

- $m=2,\ j=2$：$k+1=2^2(2\cdot2+1)=20$，$k=19$。檢查 $g(19)=f_2(2)=\tfrac23$。
- $m=5,\ j=4$：$k+1=2^5(2\cdot4+1)=288$，$k=287$。檢查 $g(287)=f_5(4)=\tfrac46=\tfrac23$。

所以 $k=19$ 與 $k=287$ 是兩個不同的 $k$，都滿足 $g(k)=\tfrac23$。（一般地，$m=3t-1,\ j=2t$（$t\ge1$）都給出 $\tfrac23$，所以有無限多個這樣的 $k$。）


## 4

### 4.1

- $f(0)=\tfrac12=0.5000\ldots$，第 $1$ 位小數是 $5$，$d_0=5$。
- $f(1)=\tfrac59=0.5555\ldots$，第 $2$ 位小數是 $5$，$d_1=5$。
- $f(2)=2.5\notin(0,1)$，$d_2=0$。
- $f(3)=\tfrac13=0.3333\ldots$，第 $4$ 位小數是 $3$，$d_3=3$。

所以 $d_0,d_1,d_2,d_3=5,5,0,3$。

$y_0=6$（$d_0=5$），$y_1=6$（$d_1=5$），$y_2=5$（$d_2=0\ne5$），$y_3=5$（$d_3=3\ne5$）。

$$y=0.6655\ldots$$

### 4.2

取常數函數 $f(n)=1$（對所有 $n\in\mathbb N$）。

**檢查。** $f(n)=1\notin(0,1)$，所以對每個 $n$ 都有 $d_n=0$。新規則下 $d_n\ne9$，所以 $y_n=9$ 對所有 $n$ 成立，即
$$y=0.999\ldots=1=f(0).$$
所以 $y$ 是 $f$ 的值，證明失效。

**原因。** 新規則產生的 $y$ 可能以無限多個 $9$ 結尾，這違反證明所需的「展開式不以無限多個 $9$ 結尾」。原證明靠「兩個這樣的展開式只要有一位不同，就是不同的數」，而 $0.999\ldots$ 與 $1.000\ldots$ 就是反例。原規則只用 $5$ 和 $6$，所以不會有這個問題。
