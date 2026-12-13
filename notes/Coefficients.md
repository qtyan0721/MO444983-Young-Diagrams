# 観測多項式の直接計算

$N$ 行に0を補い、$X_i=\lambda_i+N-i$ とする。斜標準盤の階乗行列式により

$$
B_k=\sum_{\nu\vdash k}
\frac{\det[(X_i)_{\underline{\nu_j+N-j}}]}{\det[(X_i)_{\underline{N-j}}]}.
$$

$N\ge k$ とする。$k>n$ なら全項が零。$Y_i=X_i-N+1/2$ と置く。分母はVandermonde、分子を多重線形展開すると普通のSchur多項式 $s_\mu(Y)$ の係数は

$$
\det\left[(-1)^{d_{ij}}e_{d_{ij}}(1/2-N,3/2-N,\ldots,\nu_i-i-1/2)\right],\quad
d_{ij}=\nu_i-i-\mu_j+j.
$$

負添字は0。$\mu\not\subseteq\nu$ なら零。$\nu_i=\mu_i$ の行と対応列は、下三角側の零と対角1により同時に消せる。残る添字数は $k-|\mu|$ 以下。通常の冪和が $p_j+\sum_{i=1}^N(1/2-i)^j$ であること、固定次数の基本対称式は冪和の多項式であることから、各項の係数を $N$ の多項式として扱える。固定図形に対して全ての十分大きい $N$ で左辺は一定。従って $N=0$ に多項式延長して計算できる。負の上端への延長は初等対称式の1点追加公式を逆に使う。

Frobenius展開で $s_\mu$ の冪和単項式 $p_\rho$ の係数は $\chi^\mu(\rho)/\prod i^{m_i}m_i!$。shift.py はこれをリムフック追加と行列式で計算する。pf.py は別の行列式計算を用いる。
