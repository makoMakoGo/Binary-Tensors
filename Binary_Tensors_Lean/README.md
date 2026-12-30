# The dimension of the binary two-orthogonal tensor variety

This supplement accompanies both the [standard manuscript](../Binary_Tensors.pdf) and the [aiXiv edition](../Binary_Tensors_aiXiv.pdf). It contains the Lean sources, the [verification log](./Lean.log) and a [SHA-256 manifest](./SHA256SUMS). The [theorem map](#theorem-map) links the dimension and graph results in the paper to the corresponding declarations.

## Reproduction

Use a clean copy of this directory in a temporary workspace, with [elan](https://github.com/leanprover/elan), Git and Bash available. The [toolchain file](./lean-toolchain) selects Lean 4.36.0 and [Lake configuration](./lakefile.toml) pins mathlib v4.36.0. From the copy, run the following commands in Bash. On Windows, use Git Bash with the Windows Lean toolchain.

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

The manifest covers all 26 distributed files other than the manifest itself. Fetching dependencies and their compiled libraries requires network access. [check.sh](./check.sh) compiles the project modules in dependency order and stops on the first failure. It writes `.olean` files next to the sources. [CoreCheck.lean](./CoreCheck.lean) prints selected definitions and theorem statements.

The recorded run used Git Bash on Windows, with mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and no precompiled project modules. It ended with `[ok] All source files checked.` for 21 modules. All 27 `#print axioms` reports, including supporting lemmas, list only `propext`, `Classical.choice` and `Quot.sound`. The proofs use no additional axioms, placeholders, `native_decide` or external solvers.

## How the definitions correspond to the paper

* Arbitrary.lean defines Family.allLengths as the real polynomial closure of a union over all length bounds and finite pools of row names. Family.unrestricted keeps the length bound fixed. The order is m+1. Family.Dm m contains one distinguished index and m ordinary ones. Each coordinate of a tensor is indexed by a function from these modes to Fin 2.
* Tensors.lean defines Family.tensors X D n directly by sums of products. A nonempty finite subset R of X selects at most n rows. Vectors are nonzero real pairs. Coefficients may vanish, so zero occurs already for n=1. Unused factors may be filled in arbitrarily. For each pair, after excluding any one index, there must still exist an orthogonal mode. For nonempty D this is equivalent to two distinct orthogonal modes. Normalizing factors changes only their weights.
* Geometry.lean defines Aff.zcl by common polynomial zeros. Aff.free means that no nonzero real polynomial relation holds on the given list of polynomial functions. Aff.dimEq S n combines the existence of an independent list of length n and an upper bound on every finite independent list. Aff.primeSet tests nonemptiness and primality of the vanishing ideal. Components.lean defines Aff.component by inclusion maximality among such closed subsets. The standard dimension comparison with Krull dimension is cited in the paper and is not part of the formal proof.
* The finite label model permits redundant symbols including a label carrying only one side on several rows. Its use is harmless. Such a table still produces two-orthogonal tensors. Splitting a one-sided label into independent singletons can only enlarge the family. Conversely, Plane.lean writes each nonzero vector as a nonzero scalar times (1,s) or (-s,1), with s nonnegative. Orthogonal vectors have equal s and opposite bits. Giving equal slopes in a mode the same representative row name encodes the tensor. Tensors.lean proves both inclusions after closure. This also explains why labels are sometimes called components only for exact graph patterns.

## Theorem map

| Paper | File and declarations | Scope |
|---|---|---|
| Theorem 1.1 | Filtration.lean, Components.lean, Arbitrary.lean | Family.lengthBound, transfer, pool and stabilization remove the finite pool restriction. Family.main gives both dimensions and uniqueness of the largest component. Family.unionTop proves the decomposition into the even component and the locus of length at most $N-1$. |
| Theorem 1.2 | Equality.lean, Binary.Conjecture413 | Symmetric bipartite graphs and double coverage. Full bound and equivalence. With R the entire vertex set, reachable sets count all components, including isolates. |
| Proposition 2.2 | Jacobian.lean, Charts.lean, Geometry.lean, Dense.lean, Patterns.lean | Jac.Frames.trivialKernel and jac prove injectivity at a weight specialization. Aff.lowerImage uses the inverse function theorem and analytic uniqueness. Aff.upperImage uses transcendence degree. Jac.Frames.full proves equality of the two image closures. Binary.Tab.dimension gives primality and exact dimension. |
| Corollary 2.3 and Equation (2.3) | Filtration.lean, Tensors.lean | Family.maxFormula takes a proved score upper bound and an attaining code. Family.identification identifies the union with the tensor closure. |
| Lemma 3.2 | Cover.lean, Cut.lean, Induction.lean | Binary.Tab.coverBound proves the doubled inequality for every consistent cover, including a minimum one. |

## Scope

For $N=2^{d-1}$, the full-length case uses the connectivity of the Boolean cube. [Cube.lean](./Cube.lean) proves constancy along its edges. [Threshold.lean](./Threshold.lean) and [Parity.lean](./Parity.lean) apply this to the labels and the parity of the rows. [Sharp.lean](./Sharp.lean) supplies the even words used to attain the two dimensions.

Section 2 of the manuscript explains how exact graph patterns correspond to labels and why the exact-pattern open set is dense. The comparison with Krull dimension uses the reference cited in the paper.
