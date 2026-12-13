# 先行研究と独自性の照合

2026年12月14日。問題名、番号、skew tableaux、shifted Schur functions、character reconstruction、cycle sums、Young diagrams、Kemp、Prouhet を手掛かりに、MathOverflow、arXiv、Left to Solve の公開情報と関連 GitHub PR を照合した。以下は照合範囲の記録であり、優先権の認定ではない。

## 既知の土台

- [MathOverflow 444983](https://mathoverflow.net/questions/444983/does-counting-extensions-of-standard-young-tableaux-determine-its-shape) は拡張数から転置までの一意性を問う。2023年の原投稿は面積10までの計算を述べている。[Left to Solve](https://lefttosolve.com/p/mo-444983) でも同じ問題が扱われている。
- Richard P. Stanley, [On the Enumeration of Skew Young Tableaux](https://arxiv.org/abs/math/0106115) は内側の形を固定した計数を扱う。Andrei Okounkov と Grigori Olshanski の [Shifted Schur Functions](https://arxiv.org/abs/q-alg/9605042) は斜形の次元公式とシフト対称関数の基礎である。計数公式やシフト座標そのものの発見を主張しない。
- Timothy Y. Chow と Jennifer Paulhus の [Algorithmically distinguishing irreducible characters of the symmetric group](https://arxiv.org/abs/2006.00035) は指標オラクルからの復元を扱う。本研究で直接観測するのは削除手順の総数で、任意の置換における指標を指定して照会することはできない。
- Garreth Kemp と Sanjaye Ramgoolam の [BPS states, conserved charges and centres of symmetric group algebras](https://arxiv.org/abs/1911.11649) および [A generalized dominance ordering for 1/2-BPS states](https://arxiv.org/abs/2305.06768) は、有限個の中心元や Casimir による識別に関連する。中心元の固有値を与えた場合と、固定された線形結合しか観測できない場合を区別する。

## GitHub上の接点

- [#271648](https://github.com/lefttosolve2/open-math-agents/pull/271648) は比較する2図形の小さい側の対角長により問題を3分割する。ここでの端点数による一意性判定や高々2候補という出力とは命題が異なる。
- [#282990](https://github.com/lefttosolve2/open-math-agents/pull/282990) は2手削除と内容二乗和に関連する。内容の低次モーメントを使う発想は重なる。
- @qtyan0721 の [#283548](https://github.com/lefttosolve2/open-math-agents/pull/283548)、[#284959](https://github.com/lefttosolve2/open-math-agents/pull/284959)、[#285357](https://github.com/lefttosolve2/open-math-agents/pull/285357) は順に2本の例外区間、分離した窓重み、混合型の長い3区間を扱う。照合時点では3件とも open、未マージ。一般問題の採択を意味しない。

## 今回の照合で同一命題を特定できなかった部分

1. 2つの後続観測での相殺条件から導く、隣接偶数長による反射と二候補上限。
2. 正規化終端観測に対する明示的な次数上限と、正方形比較・遠近分割による構成的復元。
3. 反射先の端点重複が最大に達するときの奇数条件と、符号を含む重複点の位置制約。

隣接分野で異なる記法のもとに同値な結果がある可能性は残る。特にモーメント問題の近似多項式、整数値多項式の基底変換、Pfaffian の展開は既存の道具である。研究記録の版・コミット時刻は当該内容を保存した時点を示す。独占的な発見、初出、査読完了の証明にはならない。
