# The dimension of the binary two-orthogonal tensor variety

在实二元张量空间 $(\mathbb R^2)^{\otimes d}$ 中，允许不同的秩一项使用不同的正交基，会使二正交张量簇的维数增大吗？本文证明，对 $d\ge 3$，其维数仍为 $2^{d-1}+d$。唯一的最高维不可约分量由适当正交基下支集落在偶权字上的张量族取闭包得到。

| 材料 | 阅读 | 源码与记录 |
| --- | --- | --- |
| 普通版 | [论文 PDF](./Binary_Tensors.pdf) | [LaTeX](./Binary_Tensors.tex) |
| aiXiv 版 | [论文 PDF](./Binary_Tensors_aiXiv.pdf) | [LaTeX](./Binary_Tensors_aiXiv.tex) |
| Lean 4 补充材料 | [复现说明与定理对照](./Binary_Tensors_Lean/README.md) | [源码](./Binary_Tensors_Lean/) · [验证日志](./Binary_Tensors_Lean/Lean.log) · [校验清单](./Binary_Tensors_Lean/SHA256SUMS) |

两版论文的数学正文、定理编号和参考文献一致，署名与 AI 使用声明有所不同。

## 研究问题

矩阵的奇异值分解允许按任意顺序逐项减去秩一项，剩余各项仍是相应残差的奇异向量对。对高阶张量，Ribot 等人证明，逐次减去临界秩一逼近具有这种顺序无关性，当且仅当分解满足**二正交性**。这意味着任意两个不同的秩一项至少在两个模态上正交。不同项对可以在不同的模态上满足这一条件。

本文考虑 $V=(\mathbb R^2)^{\otimes d}$。删去任意一个模态后，各项仍两两正交，所以分解长度至多为 $N=2^{d-1}$。令 $W_s$ 表示所有能用**至多 $s$ 项**作二正交分解的张量（含零张量）的实仿射 Zariski 闭包，记 $W=W_N$。

如果每个模态中的所有因子都沿着同一组正交基的坐标轴，则称分解为**基对齐**。在这类分解中，每个模态只需要一个角度来确定坐标轴。允许非对齐分解后，减少一项可能换来多个独立的角度。本文要回答的问题是，这些新增参数能在多大程度上补偿项数的减少？

## 从图覆盖到维数

对长度为 $r$ 的分解，在每个模态 $j$ 画一张图 $G_j$。顶点代表秩一项，两项在该模态正交时连边。二正交性恰好要求每对顶点至少在两张图中相邻。实平面中每条直线都有唯一的垂线，因此一个连通分量只需一个角度，包括孤立点。记 $c_j$ 为 $G_j$ 的连通分量数。

**固定图模式的维数（Proposition 2.2、Corollary 2.3）。** 对每个合法图模式 $G$，论文证明参数映射的 Jacobian 在非空 Zariski 开集上满秩。因此其像闭包 $X_G$ 的维数恰好等于参数个数。对 $1\le s\le N$，

$$
\dim X_G=r+\sum_{j=1}^{d}c_j,\qquad
\dim W_s=\max_{1\le r\le s}\ \max_{G\text{ on }[r]}\dim X_G.
$$

**组合上界（Theorem 1.2、Lemma 3.2）。** 下述结果证明了 [Ribot 等人提出的猜想 4.13](https://arxiv.org/pdf/2411.15935#page=18)。设 $d\ge2$，在同一组 $r\ge1$ 个顶点上取 $d$ 张满足双重覆盖条件的二部图。即使连通分量并非完全二部图，也有

$$
r+\sum_{j=1}^{d}c_j\le 2^{d-1}+d.
$$

等号成立当且仅当 $r=2^{d-1}$。证明将每个连通分量编码为一个符号，用正负号标记二部图的两侧。记 $M$ 为符号总数。在每个符号至多选一侧的约束下，记覆盖所有行所需的最少选择数为 $\tau$。Lemma 3.2 给出更强的界 $r+M\le 2^{d-1}+\tau$，再由 $\tau\le d$ 得到所需的维数上界。

## 最高维分量与维数（Theorem 1.1）

当 $r=N$ 时，组合上界迫使每个模态的图都连通。用各模态的二部着色给每一项标记一个二进制字。任意两字至少相差两位，因此选出的 $N$ 个字在超立方体中互不相邻。它们恰好占一半顶点，所有边都连接这组顶点和它的补集。由超立方体的连通性，这些字必为全部偶权字或全部奇权字。交换一个模态的两根坐标轴即可在两者之间转换。

令 $X_{\mathrm{even}}$ 为在各模态选择正交基后，支集落在偶权字上的张量族的闭包。于是

$$
W=X_{\mathrm{even}}\cup W_{N-1},\qquad
\dim W=N+d,\qquad \dim W_{N-1}=N+d-1.
$$

从全部偶权字中删去任意一个字，各模态的图仍连通，因此能达到 $N+d-1$ 维。由较短模式的严格上界，$X_{\mathrm{even}}$ 是 $W$ 唯一的最高维不可约分量。

## Lean 验证与复现

随附日志记录了 Lean 4.19.0 和 mathlib v4.19.0 下的全量检查。36 个模块全部通过，53 条 `#print axioms` 报告只涉及 `propext`、`Classical.choice` 和 `Quot.sound`。下表列出主要入口，完整对照见 [Lean 补充材料](./Binary_Tensors_Lean/README.md#theorem-map)。

| 论文结果 | Lean 入口 |
| --- | --- |
| Theorem 1.1 · 维数与唯一最高维分量 | [`Family.main`](./Binary_Tensors_Lean/Arbitrary.lean) |
| Theorem 1.2 · 图覆盖界与取等条件 | [`Binary.Conjecture413`](./Binary_Tensors_Lean/Equality.lean) |
| Proposition 2.2、Corollary 2.3 · 模式维数与极大值公式 | [`Binary.Tab.dimension`](./Binary_Tensors_Lean/Patterns.lean) · [`Family.maxFormula`](./Binary_Tensors_Lean/Filtration.lean) |
| Lemma 3.2 · 带符号表覆盖界 | [`Binary.Tab.coverBound`](./Binary_Tensors_Lean/Induction.lean) |

Lean 补充材料还保留了对齐阈值、次高维分量和四阶维数等扩展结果。这些结果在补充材料中单独列出。

如需复核，先按[复现说明](./Binary_Tensors_Lean/README.md#reproduction)校验补充材料，再从干净副本运行检查。编译论文可在两份源码的副本所在目录运行

~~~bash
latexmk -pdf Binary_Tensors.tex
latexmk -pdf Binary_Tensors_aiXiv.tex
~~~

## 主要参考文献

- Á. Ribot, E. Horobeț, A. Seigal, and E. T. Turatti, *Decomposing tensors via rank-one approximations*, SIAM J. Matrix Anal. Appl., 47 (2026), pp. 282–307, [doi:10.1137/24M1715106](https://doi.org/10.1137/24M1715106).
- Á. Ribot, *Unifying singular value decompositions of tensors via aligned orthogonality*, preprint, 2026, [arXiv:2608.03202](https://arxiv.org/abs/2608.03202).
- The Stacks Project Authors, *The Stacks Project*, Lemma 10.116.1, [Tag 00P0](https://stacks.math.columbia.edu/tag/00P0).
