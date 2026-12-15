# SignTail §4　対数係数の入力と次数管理

$P_i=[z^i]\log\sum_{r\ge0}B_rz^r$ と置く。$U_a$ の重みを $a$、単項式の重みと行番号 $i$ の差を $\ell=i-\mathrm{wt}$（以下、損失）とする。使用する公式は [RadiusBound §1](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/a4198f6983e0fa73022e9518304d7a26202f36e3/checks/radius-bound)、[AreaRigidity](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/43b0e9dbcd42f05bf53477e9b393d645d4360859/checks/area-rigidity) と対応する。特に高損失項の次数を以下で補足する。

- 損失は非負。損失 $\ell$ の普通次数（因子数）は $\ell+2$ 以下。転置不変性により偶数添字の因子数は偶数。
- 損失零は奇数行 $U_i/i$、偶数行 $U_{i/2}^2/i$。
- 損失一のうち、$2j+1$ 行で偶数添字を含む部分は、$E_a=U_{2a}$ として
$$-\sum_{a=1}^{j-1} E_aE_{j-a}-\tfrac12{\bf1}_{2\mid j}U_j^2.$$
- $4j+2$ 行と $4j$ 行の損失一で偶数添字を含む部分は順に
$$
-\tfrac12 U_{2j+1}\sum_{a=1}^{j-1} E_a E_{j-a}
-E_j\sum_{a=1}^j E_a U_{2(j-a)+1},
$$
$$
-\tfrac12 U_{2j-1}\sum_{a=1}^{j-1} E_a E_{j-a}
-E_j\sum_{a=1}^{j-1} E_a U_{2(j-a)-1}.
$$
- 損失二の $U_1^2U_aU_b$ で $a,b$ が正の偶数なら $|a-b|\le4$。$4j+2$ 行では $U_1^2 E_{j-1}E_j$ だけで、その係数を $a_j$ とする（$j\ge2$）。$a_2=19/2$。$4j$ 行で可能な対は $(j-1,j-1),(j-2,j)$ だけで、非正添字は除く。

### 4.1　一般次数の導出

背景に用いる標準恒等式は [Okounkov–Olshanski, Shifted Schur Functions](https://arxiv.org/abs/q-alg/9605042) の相対次元公式 $B_i=\sum_{|\nu|=i}s^*_\nu(\lambda)$ と Littlewood の全 Schur 和。前者は中間図形 $\nu$ ごとに削除経路を分ける。後者の対数は
$$
R_0=\sum_{a\ {\rm odd}}p_a z^a/a+\sum_{a\ge1}p_a^2 z^{2a}/(2a).
$$
行数を $q$ に水増しし $X_i=\lambda_i-i+1/2,\ p_a=\sum X_i^a,\ V=\prod_{i<j}(X_i-X_j)$。一変数演算 $T$ を
$$
X^m\mapsto\prod_{a=0}^{m-1}(X+\delta(q-1/2-a))
$$
で定める。階乗交代式より $V^{-1}\prod_i T_i\, V$ を $\exp R_0$ に施すと $\delta=1$ で所望の和を得る。分母はモニック性で不変。$\delta$ の次数が重みの損失を追跡する。固定行に対して十分大きい $q$ で計算する。

$\log T$ の $\delta^\ell$ 係数は $c_\ell X\partial^{\ell+1}+d_\ell\partial^\ell$ の形である。実際 $T e^{Xt}=(1+\delta t)^{q-1/2}\exp(X\log(1+\delta t)/\delta)$。非負整数回の反復でも前因子と $X$ に線形な指数部の形を保つ。$T^u=\sum_m\binom{u}{m}(T-1)^m$ は各 $\delta$ 次で $u$ の多項式であり、$\log(T^u e^{Xt})$ の $X$ の二次以上の係数が全非負整数 $u$ で零だから恒等零。$u=0$ で微分し、同次性を使うと主張を得る。

$D=V^{-1}\sum_i(\log T_i)V$ とする。損失 $\ell$ の $r$ 個の冪和微分の係数は、冪和の普通次数 $\ell+2-r$ 以下。実際 $l$ 個の微分が $V$ に当たると $l\le\ell+1-r$ で、残る係数は $\sum_i X_i^a(\partial_i^l V)/V$ の線形結合。$l+1$ 個の異なる変数をひとまとめにすると $l!$ 倍の単項式の分割差、すなわち完全同次式または零になる。異なる添字の和を包除で展開すれば冪和の因子数は $l+1$ 以下。$r=0$ の項は $D1=0$ により消える。

$R(u)=\log(\exp(uD)\exp R_0)$ は $\partial_u R=e^{-R}D e^R$ を満たす。$r$ 回微分は合計 $r$ 回微分した $b\le r$ 個の $R$ の積を生じる。これらの損失の和が $a$ なら帰納法で普通次数は係数込みで
$$
(\ell+2-r)+(a+2b-r)\le a+\ell+2.
$$
$\ell\ge1$ なので損失に関する帰納法が閉じる。最後に $p_a=U_a+\sum_{i=1}^q(-i+1/2)^a$ を代入する。右辺の真空和は $q$ の多項式で定数項零。固定行において安定性から $q$ の定数項を取れる。実際、固定した分割で全ての十分大きい $q$ に対し値が同じであり、任意の有限個の $U_a$ は十分な行数の分割上で代数的に独立である（冪和の独立性と、隣接差を任意の非負整数にできることによる）。よって $\delta$ で分けた各重みについても $p_0=q=0,\ p_a=U_a$ としてよい。転置は偶数添字のみを反転するため偶数因子の偶奇も従う。

### 4.2　下位二層の係数を再計算する方法

以下は $z$ の冪を省略し、各損失と重みで行を特定する。和の添字はすべて正整数。$\partial_i$ は $p_i$ による微分。$D$ の一次は $q=0$ で
$$
D_1=-\tfrac12\sum_{a,b}(a+b+1)p_a p_b\partial_{a+b+1}
-\tfrac12\sum_{a,b}ab\,p_{a+b-1}\partial_a\partial_b .
$$
これを指数関数に作用させれば前掲の損失一の式を得る。三次部分は
$$C_1=-\tfrac12\sum_{a,b}p_ap_b(p_{a+b+1}+p_{a+b-1}).$$
従って純奇数の三次で $U_1^2$ を含むものは $U_1^3,U_1^2U_3$ に限る。

$\log T$ の二次の最高微分は $X\partial^3/12$。四次部分はこの項の寄与と、一次の流れの二回目の寄与の和で
$$
\begin{aligned}
&\tfrac1{12}\sum_{a,b,c}p_ap_bp_cp_{a+b+c+2}
+\tfrac18\sum_{a+b=i+j-2}p_ap_bp_i p_j
+\tfrac1{12}\sum_{i,j,l}p_i p_j p_l p_{i+j+l-2}\\
&+\tfrac12\left(-\tfrac12\sum_{a,b}(a+b+1)p_a p_b\partial_{a+b+1} C_1
-\sum_{i,j}j p_{i+j-1}p_i\partial_j C_1\right).
\end{aligned}
$$
最初の三和は $V$ への微分数 $2,1,0$ に対応。最大添字は残りの和に 2 を足した値以下（最後の二項では三つ組の一添字を二つに分解して確認できる）。このため前掲の差の制限が従う。$p_1^2p_2p_4$ の寄与は上から順に $0,1/2,0,19/4,17/4$ で、合計 $19/2$。

