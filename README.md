# The dimension of the binary two-orthogonal tensor variety

在实二元张量空间 $(\mathbb R^2)^{\otimes d}$ 中，若一个张量分解中的任意两个秩一项至少在两个模态上正交，就称该分解为**二正交分解**。如果各项可以使用不同的正交基，二正交张量簇的维数会增大吗？本文证明，当 $d\ge 3$ 时，维数仍为 $2^{d-1}+d$，且最高维不可约分量唯一。

| 材料 | 阅读 | 源码与记录 |
| --- | --- | --- |
| 普通版 | [论文 PDF](./Binary_Tensors.pdf) | [LaTeX](./Binary_Tensors.tex) |
| aiXiv 版 | [论文 PDF](./Binary_Tensors_aiXiv.pdf) | [LaTeX](./Binary_Tensors_aiXiv.tex) |
| Lean 4 补充材料 | [复现说明与定理对照](./Binary_Tensors_Lean/README.md) | [源码](./Binary_Tensors_Lean/) · [验证日志](./Binary_Tensors_Lean/Lean.log) · [校验清单](./Binary_Tensors_Lean/SHA256SUMS) |

## 主要结果

删去任意一个模态后，各项仍两两正交，因此分解长度至多为 $N=2^{d-1}$。记 $W_s$ 为所有可用至多 $s$ 项作二正交分解的张量的实 Zariski 闭包，令 $W=W_N$。

在每个模态选取一组正交基，用二进制字标记张量坐标。记 $X_{\mathrm{even}}$ 为基任意变化时，支集仅含偶权字的张量所成集合的闭包。定理 1.1 证明，$X_{\mathrm{even}}$ 是 $W$ 唯一的最高维不可约分量，且

$$
\dim W=N+d,\qquad \dim W_{N-1}=N+d-1.
$$

## 从图覆盖到维数

对含 $r$ 项的分解，在每个模态 $j$ 画一张图 $G_j$，两项的因子在该模态正交时连边。记 $c_j$ 为 $G_j$ 的连通分量数，包括孤立点。平面中每条直线的垂线方向唯一，因此每个连通分量只需一个角度。再计入 $r$ 个权重，命题 2.2 给出固定图模式的维数，推论 2.3 将 $\dim W_s$ 化为对合法图模式的极大化问题。对任意 $s\ge 1$，

$$
\dim X_G=r+\sum_{j=1}^{d}c_j,\qquad
\dim W_s=\max_{1\le r\le\min(s,N)}\ \max_{G\text{ on }[r]}\dim X_G.
$$

减少一个秩一项可以换来多个独立角度，但能否补回损失的维数？定理 1.2 给出了答案。设 $d\ge 2$，在同一组 $r\ge 1$ 个顶点上取 $d$ 张二部图。若每对不同顶点至少在两张图中相邻，则

$$
r+\sum_{j=1}^{d}c_j\le 2^{d-1}+d,
$$

且等号成立当且仅当 $r=2^{d-1}$。这证明了 [Ribot 等人的猜想 4.13](https://arxiv.org/pdf/2411.15935#page=18)。证明的关键是引理 3.2 给出的带符号表覆盖界。

当 $r=N$ 时，每张图都连通。各模态的二部着色给出 $N$ 个两两至少相差两位的二进制字。它们占据超立方体的一半顶点，且互不相邻，因此恰为全部偶权字或全部奇权字。交换一个模态的两根坐标轴即可在两者之间转换。于是

$$
W=X_{\mathrm{even}}\cup W_{N-1}.
$$

删去任意一个偶权字后，各模态的图仍连通，恰好达到 $N+d-1$ 维。

## 复现

[Lean 补充材料](./Binary_Tensors_Lean/README.md)列出论文各项结果对应的定理和验证命令。两版论文可用以下命令编译。

~~~bash
latexmk -pdf Binary_Tensors.tex
latexmk -pdf Binary_Tensors_aiXiv.tex
~~~

## 主要参考文献

- Á. Ribot, E. Horobeț, A. Seigal, and E. T. Turatti, *Decomposing tensors via rank-one approximations*, SIAM J. Matrix Anal. Appl., 47 (2026), pp. 282–307, [doi:10.1137/24M1715106](https://doi.org/10.1137/24M1715106).
- Á. Ribot, *Unifying singular value decompositions of tensors via aligned orthogonality*, preprint, 2026, [arXiv:2608.03202](https://arxiv.org/abs/2608.03202).
- The Stacks Project Authors, *The Stacks Project*, Lemma 10.116.1, [Tag 00P0](https://stacks.math.columbia.edu/tag/00P0).
