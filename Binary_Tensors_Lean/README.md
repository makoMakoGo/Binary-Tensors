# The dimension of the binary two-orthogonal tensor variety

Supplementary Lean proofs for the accompanying manuscript. This directory is self-contained apart from the Lean toolchain, mathlib and its normal dependencies. The distribution includes source files, not precompiled project modules.

## Reproduction

Use Lean 4.19.0 and mathlib v4.19.0. With elan installed, from the extracted directory run

    lake update
    lake exe cache get
    lake env bash check.sh > reproduced.log 2>&1
    tail -1 reproduced.log
    grep 'depends on axioms' reproduced.log

The first two commands require network access. The script stops at the first failed compilation. It puts this directory first in LEAN_PATH, compiles each file in dependency order, then prints selected definitions and theorem types. The last line should read “[ok] All source files checked.” To verify file integrity before modifying the distribution, use sha256sum -c SHA256SUMS. The manifest covers every distributed file except itself.

The included Lean.log records an actual run of check.sh in a fresh directory with no local project oleans. The environment used the official release of Lean and the matching mathlib source archive, its manifest dependencies and cached compiled mathlib libraries on LEAN_PATH. Initial Lake bootstrap on a separate machine was not tested. The log includes 45 #print axioms reports. Their only dependencies are propext, Classical.choice and Quot.sound. The checks use the Lean kernel, with no new axioms, proof placeholders, native_decide or external solver. The report count includes supporting lemmas.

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
| Proposition 5.1 | Gram.lean, Outside.lean, Separation.lean, BoundaryFamily.lean, Other.lean | Gram.closureMinor and Family.topParity imply the minor obstruction. Outside.notClosure and Family.inside separate the two-term witness. Aff.extension and Family.secondComponent prove existence and the dimension lower bound. |
| Proposition 5.3 | Four.lean and Applications.lean | Binary.Tab.fourUpper and Examples.witness give all eight exact-length maxima. OrderFour.table proves the eight at-most-length dimensions using eight row names and four modes. This pool suffices by the general length bound. |

CoreCheck.lean prints the key statements. Auxiliary results on trigonometric variation and on spectral identifiability remain available in Variation.lean, Gram.lean and Unique.lean. They are not claimed as additional contributions of this article.

## Scope

This is a formalization of the indicated mathematical results. The cited equivalence of dimension conventions, the dictionary from exact geometric graph strata to the signed parametrizations, the density of the exact-pattern open set, and the complete wording of the orthogonal normal form are explained in the manuscript. The code proves the underlying critical label pattern, sharpness and its image dimension. No claim of textual formalization of every sentence or of literature priority is made.
