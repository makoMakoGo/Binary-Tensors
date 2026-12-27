# The dimension of the binary two-orthogonal tensor variety

This supplement accompanies both the [standard manuscript](../Binary_Tensors.pdf) and the [aiXiv edition](../Binary_Tensors_aiXiv.pdf). It contains the Lean sources, the [verification log](./Lean.log) and a [SHA-256 manifest](./SHA256SUMS). The two results on components and the length filtration have separate entry points.

| Paper | Lean statement | What the statement establishes |
| --- | --- | --- |
| Proposition 5.1 | [`Family.submaximalComponents`](./Submaximal.lean) | The map $j\mapsto Y_j$ is injective on $d$ modes. Each $Y_j$ is a component of $W$, has dimension $N+d-1$ and lies in $W_{N/2}$. |
| Corollary 5.2 | [`Family.plateau`](./HalfFamily.lean) | For every $N/2\le s\lt N$, the dimension of $W_s$ is $N+d-1$. |

The code uses $m=d-1$ and $N=2^m$. Thus the length bound `2^(m-1)` is $N/2$, and the dimension `2^m+m` is $N+d-1$. The component count is a lower bound. The plateau concerns dimensions and leaves equality of the underlying closed sets undecided.

## Reproduction

Use a clean copy of this directory in a temporary workspace, with [elan](https://github.com/leanprover/elan), Git and Bash available. The [toolchain file](./lean-toolchain) selects Lean 4.19.0 and [Lake configuration](./lakefile.toml) pins mathlib v4.19.0. From the copy, run the following commands in Bash. On Windows, use Git Bash with the Windows Lean toolchain.

```bash
set -e
sha256sum -c SHA256SUMS
lake update
lake exe cache get
lake env bash check.sh > reproduced.log 2>&1
tail -n 1 reproduced.log
grep -c '^\[checking\]' reproduced.log
grep 'depends on axioms' reproduced.log | cut -d: -f2- | sort | uniq -c
```

The manifest covers all 41 distributed files other than the manifest itself. Fetching dependencies and their compiled libraries requires network access. [check.sh](./check.sh) compiles the project modules in dependency order and stops on the first failure. It writes `.olean` files next to the sources. [CoreCheck.lean](./CoreCheck.lean) prints selected definitions and theorem statements.

The recorded run used Git Bash on Windows, with mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and no precompiled project modules. It ended with `[ok] All source files checked.` for 36 modules. All 53 `#print axioms` reports, including supporting lemmas, list only `propext`, `Classical.choice` and `Quot.sound`. The proofs use no additional axioms, placeholders, `native_decide` or external solvers.

## How the definitions correspond to the paper

* Arbitrary.lean defines Family.allLengths as the real polynomial closure of a union over all length bounds and finite pools of row names. Family.unrestricted keeps the length bound fixed. The order is m+1. Family.Dm m contains one distinguished index and m ordinary ones. Each coordinate of a tensor is indexed by a function from these modes to Fin 2.
* Tensors.lean defines Family.tensors X D n directly by sums of products. A nonempty finite subset R of X selects at most n rows. Vectors are nonzero real pairs. Coefficients may vanish, so zero occurs already for n=1. Unused factors may be filled in arbitrarily. For each pair, after excluding any one index, there must still exist an orthogonal mode. For nonempty D this is equivalent to two distinct orthogonal modes. Normalizing factors changes only their weights.
* Geometry.lean defines Aff.zcl by common polynomial zeros. Aff.free means that no nonzero real polynomial relation holds on the given list of polynomial functions. Aff.dimEq S n combines the existence of an independent list of length n and an upper bound on every finite independent list. Aff.primeSet tests nonemptiness and primality of the vanishing ideal. Components.lean defines Aff.component by inclusion maximality among such closed subsets. The standard dimension comparison with Krull dimension is cited in the paper and is not part of the formal proof.
* The finite label model permits redundant symbols including a label carrying only one side on several rows. Its use is harmless. Such a table still produces two-orthogonal tensors. Splitting a one-sided label into independent singletons can only enlarge the family. Conversely, Plane.lean writes each nonzero vector as a nonzero scalar times (1,s) or (-s,1), with s nonnegative. Orthogonal vectors have equal s and opposite bits. Giving equal slopes in a mode the same representative row name encodes the tensor. Tensors.lean proves both inclusions after closure. This also explains why labels are sometimes called components only for exact graph patterns.

## Theorem map

| Paper | File and declarations | Scope |
|---|---|---|
| Theorem 1.1 | Filtration.lean, Components.lean, Arbitrary.lean | Family.lengthBound, transfer, pool and stabilization remove the finite pool restriction. Family.main combines the two dimensions, the union with the shorter locus, uniqueness of the largest component, and existence of a second component. Family.allDimension gives the dimension over all finite lengths. |
| Theorem 1.2 | Equality.lean, Binary.Conjecture413 | Symmetric bipartite graphs and double coverage. Full bound and equivalence. With R the entire vertex set, reachable sets count all components, including isolates. |
| Proposition 2.2 | Jacobian.lean, Charts.lean, Geometry.lean, Dense.lean, Patterns.lean | Jac.Frames.trivialKernel and jac prove injectivity at a weight specialization. Aff.lowerImage uses the inverse function theorem and analytic uniqueness. Aff.upperImage uses transcendence degree. Jac.Frames.full proves equality of the two image closures. Binary.Tab.dimension gives primality and exact dimension. |
| Corollary 2.3 and Equation (2.3) | Filtration.lean, Tensors.lean | Family.maxFormula takes a proved score upper bound and an attaining code. Family.identification identifies the union with the tensor closure. |
| Lemma 3.2 | Cover.lean, Cut.lean, Induction.lean | Binary.Tab.coverBound proves the doubled inequality for every consistent cover, including a minimum one. |
| Lemma 4.1 and Theorem 4.2 | Cube.lean, Threshold.lean, Parity.lean, Sharp.lean, Common.lean, Alignment.lean | Cube.cubeCut is the separation version needed here. Binary.Tab.alignment, sameParity, holes and boundary describe long and critical tables. Sharp.sharp is the sharpness construction. Family.long embeds each long image closure in the even model, with a possible flip. |
| Corollary 4.3 | Applications.lean | Binary.Tab.critical gives dimension and primality for every mixed critical table, m at least three. |
| Proposition 5.1 | [Submaximal.lean](./Submaximal.lean) | `Family.submaximalComponents` combines separation, maximality, dimension and containment in the filtration. |
| Corollary 5.2 | [HalfFamily.lean](./HalfFamily.lean) | `Family.plateau` proves the dimension for every bound in the upper half of the filtration below $N$. |
| Proposition 5.3 | Four.lean and Applications.lean | Binary.Tab.fourUpper and Examples.witness give all eight exact-length maxima. OrderFour.table proves the eight at-most-length dimensions using eight row names and four modes. This pool suffices by the general length bound. |

## Proof guide for Proposition 5.1 and Corollary 5.2

1. **Dimension and containment.** [HalfFamily.lean](./HalfFamily.lean) fixes bit $j$ to zero in the full parity code and gives every surviving row its own label in mode $j$. `Family.halfSize` counts the rows, `Family.halfDimension` computes the dimension of the image closure, and `Family.halfSub` places it in every $W_s$ with $s\ge N/2$. Combining these results with the upper bound for $W_{N-1}$ already proves `Family.plateau`.
2. **Separation.** [Gram.lean](./Gram.lean) and [MaskedGram.lean](./MaskedGram.lean) give the polynomial minor identity on a chosen set of modes. [HalfWitness.lean](./HalfWitness.lean) and [HalfSupport.lean](./HalfSupport.lean) construct a tensor in $Y_j$ that violates the identities for the top component and every $Y_k$ with $k\ne j$. The code allows any nonzero surviving word for the second summand. The paper uses a word of weight two.
3. **Maximality.** [StrictDimension.lean](./StrictDimension.lean) proves `Aff.equalOfInclusion` by adjoining a separating polynomial to an independent family. [Submaximal.lean](./Submaximal.lean) applies this result to show that each $Y_j$ is itself a component and that distinct modes give distinct components.

The earlier bound $N+2$ remains available as `Family.secondComponent` in [Other.lean](./Other.lean) and is used by `Family.main`. For the stronger result, use `Family.submaximalComponents`. Corollary 4.3 separately computes $N+2$ for a fixed mixed pattern at the critical length $N-d+1$ when $d\ge4$.

## Scope

Lean verifies the critical label pattern, sharpness and image dimension. The manuscript explains the translation to the geometric normal form, the correspondence with exact graph patterns and the density of the exact-pattern open set. The comparison with Krull dimension uses the reference cited in the paper. The rank example and the discussion of identifiability in Section 5 are outside the formal claims. Supporting spectral lemmas are available in [Gram.lean](./Gram.lean) and [Unique.lean](./Unique.lean).
