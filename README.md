# Binary Two-Orthogonal Tensors

**The dimension of the binary two-orthogonal tensor variety** — 论文手稿、编译版 PDF 与 Lean 4 形式化证明仓库。

- 论文 PDF：[Binary_Tensors.pdf](./Binary_Tensors.pdf)
- LaTeX 源码：[Binary_Tensors.tex](./Binary_Tensors.tex)
- aiXiv 版：[论文 PDF](./Binary_Tensors_aiXiv.pdf) 与 [LaTeX 源码](./Binary_Tensors_aiXiv.tex)
- Lean 4 形式化验证：[Binary_Tensors_Lean/](./Binary_Tensors_Lean/)（Lean 4.19.0 + mathlib v4.19.0，无 `sorry`、无额外公理）

---

## 一、这篇论文到底在研究什么？（通俗导读）

### 1. 背景：从矩阵 SVD 到“二正交”张量
做矩阵的奇异值分解（SVD）时，矩阵可以写成一堆秩 1 矩阵之和。你先减掉其中任何一项，剩下的奇异向量都不会受影响——也就是说，**拆解结果与减去的顺序无关**。

但到了三阶及以上的张量，一般情况先减掉一项，剩下的临界秩 1 逼近就会全乱。Ribot、Horobeț、Seigal 与 Turatti 在 *SIAM Journal on Matrix Analysis and Applications*（SIMAX 2026）的论文中给出了精确刻画：**一个张量分解与拆解顺序无关，当且仅当它是二正交（two-orthogonal）的**——任意两个秩 1 项，至少要在 **2 个维度（mode）** 上互相垂直。

本文聚焦最基础、但组合结构已经非常微妙的情形：**二元张量** $V = (\mathbb{R}^2)^{\otimes d}$（$d \ge 3$，即 $2 \times 2 \times \cdots \times 2$ 张量，全空间维数为 $2^d$）。删去任意一个维度后，剩下的秩 1 项在 $(\mathbb{R}^2)^{\otimes (d-1)}$ 中两两正交，因此二正交分解最多只有 $N = 2^{d-1}$ 项。

### 2. 核心矛盾与原论文的公开猜想（Conjecture 4.13）
我们关心的问题是：**所有二元二正交张量构成的集合（取实仿射 Zariski 闭包 $W$），它的维数到底是多少？结构长什么样？**

这里有一个很微妙的拉锯战：
- **老实做法（基对齐 / basis-aligned）**：所有项在每个维度里都共用同一套正交坐标系。此时最多放满 $N = 2^{d-1}$ 项，加上 $d$ 个维度的旋转角度，总自由度是 $2^{d-1} + d$。
- **取巧做法（拆坐标系 / nonaligned）**：因为二正交只要求每对项在“任意 2 个维度”垂直，并不要求所有维度共用同一套坐标系，所以完全可以**故意少放几项（项数 $r$ 变小），换来在某个维度里同时塞进好几套各自独立旋转的坐标系（角度自由度 $\sum_{j=1}^d c_j$ 变多）**。

如果把每个维度里的正交关系画成图 $G_j$，每个连通块对应一个独立的旋转角（包括孤立点），那么总自由度（期望维数）就是“项数 + 连通块总数”：$r + \sum_{j=1}^d c_j$。

SIMAX 原论文提出了核心猜想 **Conjecture 4.13**（原文只验算了 $d=3,4$）：

> 无论怎么减少项数、怎么拆独立坐标系，总自由度永远满足
> $$r + \sum_{j=1}^d c_j \le 2^{d-1} + d,$$
> 并且**只有放满 $r = 2^{d-1}$ 项时才能取到等号**。

---

## 二、核心结论一览

本文严格解决了上述猜想，并将结论完整落地为二元二正交张量簇的维数与几何结构刻画：

1. **严格解决并略微加强 Conjecture 4.13（Theorem 1.2）**
   对任意 $d \ge 2$ 与任意 $d$ 个顶点集为 $[r]$ 的二部图（甚至不需要假设连通块是完全二部图），只要每对不同顶点至少被覆盖两次，就有
   $$r + \sum_{j=1}^d c_j \le 2^{d-1} + d,$$
   且等号成立**当且仅当** $r = 2^{d-1}$。

2. **确定张量簇的精确维数与唯一最高维分量（Theorem 1.1）**
   对所有 $d \ge 3$，记 $N = 2^{d-1}$、$b = N - d + 1$，则：
   $$W = X_{\mathrm{even}} \cup W_b, \qquad \dim W = N + d, \qquad \dim W_{N-1} = N + d - 1.$$
   也就是说，$W$ 在 $2^d$ 维空间中是真子簇（余维数 $N-d>0$），且维数最高的那一大块**唯一**就是“各维度共用一套正交基、支集落在偶权重位置”的那一族 $X_{\mathrm{even}}$。

3. **每个固定图模式都没有“维数水分”（Proposition 2.2 & Corollary 2.3）**
   原论文只给出每个合法图描述的期望维数上界 $r + \sum c_j$；本文通过构造显式多项式坐标卡并证明 Jacobian 满秩，证明**所有二元合法图描述均严格达到期望维数**，从而把 $\dim W_s$ 彻底转化为有限组合极大值问题。

4. **什么时候开始允许“拆坐标系”？（Theorem 4.2 & Corollary 4.3）**
   - 只要项数 $r > b = 2^{d-1} - d + 1$，所有维度的正交图都必然连通，**不可能**拆出独立坐标系，分解自动基对齐；
   - 刚好降到临界长度 $r = b$ 时，第一次出现非对齐分解；对 $d \ge 4$，本文给出了此时所有非对齐分解的**唯一标准型**（恰好一个维度不连通且恰有 2 个连通块），其闭包维数为 $N + 2$。

5. **次高维不可约分量与长度过滤的维数平台（Proposition 5.1、Corollary 5.2）**

   固定一个模态 $j$，在其余 $d-1$ 个模态上取全部 $q=2^{d-2}$ 个偶权字，并让每一项在模态 $j$ 的向量独立变化。这个族的闭包 $Y_j$ 有 $q$ 个系数、$q$ 个自由模态的角度和 $d-1$ 个公共基的角度。由 Proposition 2.2 得到
   $$\dim Y_j=q+q+(d-1)=N+d-1.$$

   在指定模态上对中心化 Gram 矩阵作张量积，在其余模态上取单位矩阵，所得多项式子式可以区分每一对 $Y_j,Y_k$，也能将它们与 $X_{\mathrm{even}}$ 区分开。结合 Theorem 1.1 的上界和不可约闭集的维数比较，得到至少 $d$ 个互异的次高维不可约分量。由于 $Y_j\subseteq W_{N/2}\subseteq W_s\subseteq W_{N-1}$，对所有 $N/2\le s<N$ 都有
   $$\dim W_s=N+d-1.$$

   $d\ge4$ 时，产生这些分量的长度 $N/2$ 小于临界长度 $b$。Corollary 4.3 中的 $N+2$ 则是长度恰为 $b$ 的非对齐族闭包的维数。

6. **4 阶张量（$2\times 2\times 2\times 2$）的完整维数表（Proposition 5.3）**
   完整算出 $d=4$ 下所有长度 $r=1,\dots,8$ 的最大连通块数 $M_r$ 与层维数 $\dim W_r$：

   | $r$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
   | --- | --: | --: | --: | --: | --: | --: | --: | --: |
   | $M_r$ | 4 | 6 | 6 | 7 | 5 | 4 | 4 | 4 |
   | $r + M_r$ | 5 | 8 | 9 | **11** | **10** | 10 | 11 | 12 |
   | $\dim W_r$ | 5 | 8 | 9 | 11 | 11 | 11 | 11 | 12 |

   这里出现了一个很有意思的非单调现象：**4 项模式已经能拼出 11 维，而任何 5 项模式最多只能到 10 维**，导致过滤维数在 $W_4, W_5, W_6, W_7$ 上形成了一段 11 维平台。

---

## 三、论文结构与证明脉络

全篇逻辑呈清晰的线性推进：

- **Section 1（Introduction）**：介绍二正交分解背景与核心记号，前置陈述主定理（Theorem 1.1 与 Theorem 1.2）及全文结构。
- **Section 2（Graphical descriptions and expected dimension）**：建立实仿射 Zariski 框架，证明所有二元合法图描述均达到期望维数 $r + \sum c_j$（Proposition 2.2，Corollary 2.3）。
- **Section 3（Signed tables and proof of Theorem 1.2）**：将二部图组翻译为带符号表（signed table），引入最小覆盖数 $\tau$，通过“归一化 → 单列删除与单点重叠抵消 → 活跃符号二次平均”证明核心覆盖界 $r + M \le 2^{d-1} + \tau$（Lemma 3.2），进而推出 Theorem 1.2 及取等充要条件。
- **Section 4（A sharp threshold for basis alignment）**：结合超立方体 $Q_{d-1}$ 的连通性与超连通性（Lemma 4.1），确定基对齐的精确长度阈值 $b = 2^{d-1} - d + 1$ 与临界标准型（Theorem 4.2，Corollary 4.3）。
- **Section 5（Geometry of the binary two-orthogonal variety）** 证明 Theorem 1.1，构造次高维分量并推出一般维数平台，给出普通秩为 2、最短二正交长度为 4 的例子和四阶维数序列，讨论泛型可识别性的适用范围。

---

## 四、仓库目录

```text
.
├── Binary_Tensors.tex          # 论文 LaTeX 源码
├── Binary_Tensors.pdf          # 普通版 PDF（15 页）
├── Binary_Tensors_aiXiv.tex    # aiXiv 版 LaTeX 源码
├── Binary_Tensors_aiXiv.pdf    # aiXiv 版 PDF（15 页）
├── Binary_Tensors_Lean/        # Lean 4 形式化证明源码、校验脚本与验证日志
│   ├── README.md               # Lean 证明说明与定理对照表
│   ├── SHA256SUMS              # 补充材料文件完整性校验清单
│   ├── check.sh                # 依赖序全量检查脚本
│   ├── Lean.log                # 实际内核检查记录（仅依赖标准公理）
│   └── *.lean                  # 各模块形式化证明文件
└── README.md                   # 本说明文档
```

---

## 五、论文编译与 Lean 4 验证复现

### 编译论文 PDF
```bash
latexmk -pdf Binary_Tensors.tex
latexmk -pdf Binary_Tensors_aiXiv.tex
```

### 校验与复现 Lean 4 形式化证明
在 `Binary_Tensors_Lean/` 目录下可先验证文件完整性：
```bash
cd Binary_Tensors_Lean
sha256sum -c SHA256SUMS
```

使用 Lean `4.19.0` 与 mathlib `v4.19.0`（需安装 `elan`）从头复现内核检查：
```bash
lake update
lake exe cache get
lake env bash check.sh > reproduced.log 2>&1
tail -n 1 reproduced.log
grep 'depends on axioms' reproduced.log
```

论文主结果与 Lean 顶层声明对应关系如下（详见 [Binary_Tensors_Lean/README.md](./Binary_Tensors_Lean/README.md)）：

| 论文结果 | Lean 声明 |
| --- | --- |
| Theorem 1.1（主维数定理与唯一最高维分量） | `Family.main`, `Family.allDimension` |
| Theorem 1.2（Conjecture 4.13 组合界与取等条件） | `Binary.Conjecture413` |
| Proposition 2.2（固定图描述达到期望维数） | `Binary.Tab.dimension` |
| Corollary 2.3 & Eq. (2.3)（层维数极大值公式） | `Family.maxFormula`, `Family.identification` |
| Lemma 3.2（带符号表覆盖界） | `Binary.Tab.coverBound` |
| Lemma 4.1 & Theorem 4.2（基对齐阈值与临界结构） | `Cube.cubeCut`, `Binary.Tab.alignment`, `Family.long` |
| Corollary 4.3（临界非对齐轨迹维数） | `Binary.Tab.critical` |
| Proposition 5.1（至少 $d$ 个次高维不可约分量） | `Family.submaximalComponents` |
| Corollary 5.2（一般维数平台） | `Family.plateau` |
| Proposition 5.3（4 阶完整维数表） | `OrderFour.table` |

---

## 六、主要参考文献

- Á. Ribot, E. Horobeț, A. Seigal, and E. T. Turatti, *Decomposing tensors via rank-one approximations*, SIAM J. Matrix Anal. Appl., 47 (2026), pp. 282–307, [doi:10.1137/24M1715106](https://doi.org/10.1137/24M1715106).
- Á. Ribot, *Unifying singular value decompositions of tensors via aligned orthogonality*, preprint, 2026, [arXiv:2608.03202](https://arxiv.org/abs/2608.03202).
- N. Alon, *On bipartite coverings of graphs and multigraphs*, [arXiv:2307.16784](https://arxiv.org/abs/2307.16784).
- Y.-C. Chen, *Super connectivity of $k$-regular interconnection networks*, Appl. Math. Comput., 217 (2011), pp. 8489–8494, [doi:10.1016/j.amc.2011.03.051](https://doi.org/10.1016/j.amc.2011.03.051).
- The Stacks Project Authors, *The Stacks Project*, Lemma 10.116.1, [Tag 07NB](https://stacks.math.columbia.edu/tag/07NB).
