# The dimension of the binary two-orthogonal tensor variety

Lean proofs for the [paper](../Binary_Tensors.pdf). The project uses [Lean 4.36.0](./lean-toolchain) and [mathlib v4.36.0](./lakefile.toml).

## Theorem map

| Paper | Lean declaration | Result |
| --- | --- | --- |
| Theorem 1.1 | [`Family.main`](./Arbitrary.lean) | Dimensions of $W$ and $W_{N-1}$ and uniqueness of the component of largest dimension |
| Theorem 1.2 | [`Binary.Conjecture413`](./Equality.lean) | Component bound for bipartite graphs and its equality case |
| Proposition 2.2 | [`Binary.Tab.dimension`](./Patterns.lean) | Dimension and irreducibility of the image closure for a fixed pattern |
| Corollary 2.3 | [`Family.identification`](./Tensors.lean), [`Family.maxFormula`](./Filtration.lean) | Description of $W_s$ by a union of patterns and its dimension from an attained upper bound |
| Lemma 3.2 | [`Binary.Tab.coverBound`](./Induction.lean) | Signed-table inequality for every consistent cover |

## Notation

The code uses $m=d-1$ and $N=2^m$. In [Arbitrary.lean](./Arbitrary.lean), `Family.allLengths` represents $W$ and `Family.unrestricted` with length bound $s$ represents $W_s$. [`Family.unionTop`](./Components.lean) decomposes $W$ into the even component and $W_{N-1}$.

A signed table assigns a label and a sign to each row in each mode. For a graph pattern, the label identifies a connected component and the sign selects one side of its bipartition. [`Aff.dimEq`](./Geometry.lean) expresses dimension as the maximum number of algebraically independent polynomial functions on a set.

## Reproduction

Run these commands in a clean copy of this directory with elan, Git and Bash installed. On Windows, use Git Bash.

~~~bash
set -e
sha256sum -c SHA256SUMS
lake update
lake exe cache get
lake env bash check.sh > reproduced.log 2>&1
tail -n 1 reproduced.log
~~~

[`check.sh`](./check.sh) compiles the 21 modules in dependency order. A successful run ends with `[ok] All source files checked.` The [verification log](./Lean.log) includes 27 axiom reports and the declarations printed by [CoreCheck.lean](./CoreCheck.lean).
