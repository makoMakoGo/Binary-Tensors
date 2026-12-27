# The dimension of the binary two-orthogonal tensor variety

本文研究实二元张量的二正交分解，证明了 Ribot、Horobeț、Seigal 和 Turatti 提出的 **Conjecture 4.13**。对任意 $d\ge 3$，记 $N=2^{d-1}$。二正交张量簇 $W$ 有唯一一个维数为 $N+d$ 的不可约分量，以及**至少 $d$ 个维数为 $N+d-1$ 的不可约分量**。后者只用 $N/2$ 项就能构造出来。

| 材料 | 阅读 | 源码与记录 |
| --- | --- | --- |
| 普通版 | [论文 PDF](./Binary_Tensors.pdf) | [LaTeX](./Binary_Tensors.tex) |
| aiXiv 版 | [论文 PDF](./Binary_Tensors_aiXiv.pdf) | [LaTeX](./Binary_Tensors_aiXiv.tex) |
| Lean 4 补充材料 | [复现说明与定理对照](./Binary_Tensors_Lean/README.md) | [源码](./Binary_Tensors_Lean/) · [验证日志](./Binary_Tensors_Lean/Lean.log) · [校验清单](./Binary_Tensors_Lean/SHA256SUMS) |

两版论文的数学正文、定理编号和参考文献一致，署名与 AI 使用声明有所不同。

## 研究问题

矩阵的奇异值分解允许按任意顺序逐项减去秩一项，剩余各项仍是相应残差的奇异向量对。对高阶张量，Ribot 等人证明，逐次减去临界秩一逼近具有这种顺序无关性，当且仅当分解满足**二正交性**。这意味着任意两个不同的秩一项至少在两个模态上正交。不同项对可以在不同的模态上满足这一条件。

本文考虑 $V=(\mathbb R^2)^{\otimes d}$。删去任意一个模态后，各项仍两两正交，所以分解长度至多为 $N$。令 $W_s$ 表示所有能用**至多 $s$ 项**作二正交分解的张量（含零张量）的实仿射 Zariski 闭包，记 $W=W_N$。

如果每个模态中的所有因子都沿着同一组正交基的坐标轴，则称分解为**基对齐**。在这类分解中，每个模态只需要一个角度来确定坐标轴。允许非对齐分解后，减少一项可能换来多个独立的角度。本文要回答的问题是，这些新增参数能在多大程度上补偿项数的减少？

## 从图覆盖到维数

对长度为 $r$ 的分解，在每个模态 $j$ 画一张图 $G_j$。顶点代表秩一项，两项在该模态正交时连边。二正交性恰好要求每对顶点至少在两张图中相邻。实平面中每条直线都有唯一的垂线，因此一个连通分量只需一个角度，包括孤立点。记 $c_j$ 为 $G_j$ 的连通分量数。

**固定图模式的维数（Proposition 2.2、Corollary 2.3）。** 对每个合法图模式 $G$，论文证明参数映射的 Jacobian 在非空 Zariski 开集上满秩。因此其像闭包 $X_G$ 的维数恰好等于参数个数。对 $1\le s\le N$，

$$
\dim X_G=r+\sum_{j=1}^{d}c_j,\qquad
\dim W_s=\max_{1\le r\le s}\ \max_{G\text{ on }[r]}\dim X_G.
$$

**组合上界（Theorem 1.2、Lemma 3.2）。** 设 $d\ge2$，在同一组 $r\ge1$ 个顶点上取 $d$ 张满足双重覆盖条件的二部图。即使连通分量并非完全二部图，也有

$$
r+\sum_{j=1}^{d}c_j\le 2^{d-1}+d.
$$

等号成立当且仅当 $r=2^{d-1}$。证明将每个连通分量编码为一个符号，用正负号标记二部图的两侧。记 $M$ 为符号总数。在每个符号至多选一侧的约束下，记覆盖所有行所需的最少选择数为 $\tau$。Lemma 3.2 给出更强的界 $r+M\le 2^{d-1}+\tau$，再由 $\tau\le d$ 得到所需的维数上界。

## 最高维分量与次高维分量

**满长度与对齐阈值（Theorems 1.1、4.2）。** 令 $X_{\mathrm{even}}$ 为在各模态选择正交基后，支集落在偶权二进制字上的张量族的闭包。偶权字中 1 的个数为偶数，任意两个不同的偶权字至少相差两位。记 $b=N-d+1$，则

$$
W=X_{\mathrm{even}}\cup W_b,\qquad
\dim W=N+d,\qquad \dim W_{N-1}=N+d-1.
$$

当 $r\gt b$ 时，所有分解都基对齐，适当选取坐标轴后支集包含于偶权字集。唯一的最高维不可约分量是 $X_{\mathrm{even}}$。对 $d\ge4$，长度恰为 $b$ 的非对齐分解只有一个模态的图不连通，且该图恰有两个连通分量。这一临界族的闭包维数为 $N+2$（Corollary 4.3）。

### 为什么只用一半的项就能达到次高维？

固定一个模态 $j$，在其余 $d-1$ 个模态上取全部 $q=2^{d-2}=N/2$ 个偶权字。它们已经保证了两两在至少两个模态上正交，所以第 $j$ 个模态中的每个向量都可以自由选择。记所得张量族的闭包为 $Y_j$。每个自由向量吸收了对应项的系数，贡献两个参数，其余模态各贡献一个公共基的角度。由 Proposition 2.2，

$$
\dim Y_j=2q+(d-1)=N+d-1.
$$

**Proposition 5.1** 利用模态展开的 Gram 矩阵构造多项式，证明 $Y_1,\ldots,Y_d$ 两两不同，且每个都是 $W$ 的不可约分量。对 $d=3$，这三个分量和 $X_{\mathrm{even}}$ 构成全部分量。对 $d\ge4$，完整分类仍是开放问题。

**Corollary 5.2** 由 $Y_j\subseteq W_{N/2}\subseteq W_s\subseteq W_{N-1}$ 以及两端维数相同，得到整个区间上的维数平台

$$
\dim W_s=N+d-1\qquad (2^{d-2}\le s\lt 2^{d-1}).
$$

## 四阶例子

当 $d=4$ 时，最大长度为 $N=8$，基对齐的临界长度为 $b=5$。记 $M_r$ 为所有合法的 $r$ 项模式中连通分量总数的最大值。Proposition 5.3 给出下表。

| 长度 $r$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --: | --: | --: | --: | --: | --: | --: | --: |
| $M_r$ | 4 | 6 | 6 | 7 | 5 | 4 | 4 | 4 |
| 固定长度模式的最大维数 $r+M_r$ | 5 | 8 | 9 | **11** | **10** | 10 | 11 | 12 |
| 过滤项维数 $\dim W_r$ | 5 | 8 | 9 | **11** | **11** | **11** | **11** | 12 |

四项模式已经达到 11 维，五项模式最多只有 10 维。由于 $W_5$ 包含 $W_4$，最后一行取的是上一行从左到右的累计最大值。从 $W_4$ 到 $W_7$ 都是 11 维，单凭维数无法判断这些集合是否相等。

## 二正交长度与普通秩

记 $\ell_2(T)$ 为张量 $T$ 的最短二正交分解长度。若存在长度为 $r$ 的二正交分解，则 $\operatorname{rank}_{\mathbb R}(T)\le\ell_2(T)\le r$。第 5.1 节给出了严格不等式的例子

$$
T=4e_{000}+e_{011}+e_{101}+e_{110}
=\tfrac14\big((2e_0+e_1)^{\otimes3}+(2e_0-e_1)^{\otimes3}\big).
$$

这个张量的普通实秩为 2，最短二正交长度为 4。若存在两项或三项的二正交分解，由双重覆盖条件和 Theorem 4.2 可知，至少两个模态的图连通。各模态的 Gram 矩阵均为 $\operatorname{diag}(17,2)$，所以连通模态的坐标轴由标准基确定。将四个非零坐标投影到这两个模态，会得到四个不同的坐标对，而每个秩一项只能占据其中一个。因此至少需要四项。

## Lean 验证与复现

随附日志记录了 Lean 4.19.0 和 mathlib v4.19.0 下的全量检查。36 个模块全部通过，53 条 `#print axioms` 报告只涉及 `propext`、`Classical.choice` 和 `Quot.sound`。下表列出主要入口，完整对照见 [Lean 补充材料](./Binary_Tensors_Lean/README.md#theorem-map)。

| 论文结果 | Lean 入口 |
| --- | --- |
| Theorem 1.1 · 维数与唯一最高维分量 | [`Family.main`](./Binary_Tensors_Lean/Arbitrary.lean) |
| Theorem 1.2 · 图覆盖界与取等条件 | [`Binary.Conjecture413`](./Binary_Tensors_Lean/Equality.lean) |
| Proposition 2.2、Corollary 2.3 · 模式维数与极大值公式 | [`Binary.Tab.dimension`](./Binary_Tensors_Lean/Patterns.lean) · [`Family.maxFormula`](./Binary_Tensors_Lean/Filtration.lean) |
| Lemma 3.2 · 带符号表覆盖界 | [`Binary.Tab.coverBound`](./Binary_Tensors_Lean/Induction.lean) |
| Theorem 4.2、Corollary 4.3 · 对齐阈值与临界模式 | [`Family.long`](./Binary_Tensors_Lean/Alignment.lean) · [`Binary.Tab.boundary`](./Binary_Tensors_Lean/Threshold.lean) · [`Binary.Tab.critical`](./Binary_Tensors_Lean/Applications.lean) |
| Proposition 5.1 · 次高维不可约分量 | [`Family.submaximalComponents`](./Binary_Tensors_Lean/Submaximal.lean) |
| Corollary 5.2 · 一般维数平台 | [`Family.plateau`](./Binary_Tensors_Lean/HalfFamily.lean) |
| Proposition 5.3 · 四阶固定长度与过滤维数 | [`Binary.Tab.fourUpper` 和 `Examples.witness`](./Binary_Tensors_Lean/Four.lean) · [`OrderFour.table`](./Binary_Tensors_Lean/Applications.lean) |

形式化覆盖上表的数学结果。论文中从临界标签模式到几何标准型的解释、普通秩反例及可识别性讨论由正文给出。论文没有对 $W$ 的每个不可约分量都作出泛型唯一性断言。

如需复核，先按[复现说明](./Binary_Tensors_Lean/README.md#reproduction)校验补充材料，再从干净副本运行检查。编译论文可在两份源码的副本所在目录运行

~~~bash
latexmk -pdf Binary_Tensors.tex
latexmk -pdf Binary_Tensors_aiXiv.tex
~~~

## 主要参考文献

- Á. Ribot, E. Horobeț, A. Seigal, and E. T. Turatti, *Decomposing tensors via rank-one approximations*, SIAM J. Matrix Anal. Appl., 47 (2026), pp. 282–307, [doi:10.1137/24M1715106](https://doi.org/10.1137/24M1715106).
- Á. Ribot, *Unifying singular value decompositions of tensors via aligned orthogonality*, preprint, 2026, [arXiv:2608.03202](https://arxiv.org/abs/2608.03202).
- N. Alon, *On bipartite coverings of graphs and multigraphs*, [arXiv:2307.16784](https://arxiv.org/abs/2307.16784).
- Y.-C. Chen, *Super connectivity of k-regular interconnection networks*, Appl. Math. Comput., 217 (2011), pp. 8489–8494, [doi:10.1016/j.amc.2011.03.051](https://doi.org/10.1016/j.amc.2011.03.051).
- The Stacks Project Authors, *The Stacks Project*, Lemma 10.116.1, [Tag 07NB](https://stacks.math.columbia.edu/tag/07NB).
