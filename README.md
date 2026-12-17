# EvenClifford - Formal Verification (Lean 4)

This repository contains a Lean 4 formalization (without Mathlib) of selected integer statements about `2m x 2m` skew-symmetric matrices for `m >= 2` and about the generator family `cl40LieGens` at `m = 8` (`16 x 16`). The exact compiler version is set by [`lean.yml`](./.github/workflows/lean.yml).

## Verified Files

| File | Contents |
| --- | --- |
| [`EvenClifford_01a_SumBase.lean`](./EvenClifford_01a_SumBase.lean) | Core definitions `Mat N`, `IsSkew`, `F`, `matSub`, `matSmul`, the predicate `InLieLatticeFrom`, the family `cl40LieGens`, and the bound `cl40_lie_lattice_lower_bound` at `m = 8`. |
| [`EvenClifford_05_ExactQuotient.lean`](./EvenClifford_05_ExactQuotient.lean) | Predicates `StarSpanningLattice m`, `InGeneratedLattice m`, `InLatticeInv m`, the structure `BitSyndrome m`, functions `canonicalizeSyndrome m`, `decodeBitSyndrome m`, `repMatrix m`, `packBitSyndrome m`, the quantity `quotientIndexLog2 m`, and the Module 6 lemmas. |
| [`EvenClifford_06_Bridge.lean`](./EvenClifford_06_Bridge.lean) | Summary module over [`EvenClifford_01a_SumBase.lean`](./EvenClifford_01a_SumBase.lean) and [`EvenClifford_05_ExactQuotient.lean`](./EvenClifford_05_ExactQuotient.lean) with six public theorems in the namespace `EvenClifford06Bridge` and `#print axioms` checks. |

## Formally Proved Statements

1. **Equivalence of three lattice predicates (`EvenClifford06Bridge.lattice_three_way_iff`, `2 <= m`).**
   For every matrix `X : Mat (2 * m)`, the predicates `StarSpanningLattice m _ X`, `InGeneratedLattice m X`, and `InLatticeInv m X` are pairwise equivalent.
2. **Coset classification via bit encodings (`exact_quotient_bridge_certificate`, `skew_coset_iff_packBitSyndrome_decode_eq`, `2 <= m`).**
   - The arithmetic equality `quotientIndexLog2 m = m * m + 1` holds.
   - For every matrix `X : Mat (2 * m)` satisfying `IsSkew X`, the difference `matSub X (repMatrix m (decodeBitSyndrome m X))` satisfies `StarSpanningLattice m _`.
   - If `canonicalizeSyndrome m b1 = b1` and `canonicalizeSyndrome m b2 = b2`, then `StarSpanningLattice m _ (matSub (repMatrix m b1) (repMatrix m b2))` implies `b1 = b2`.
   - Membership of `matSub (repMatrix m b1) (repMatrix m b2)` in `StarSpanningLattice m _` is equivalent to `packBitSyndrome m (canonicalizeSyndrome m b1) = packBitSyndrome m (canonicalizeSyndrome m b2)`.
   - For all `X, Y : Mat (2 * m)` with `IsSkew X` and `IsSkew Y`, membership of `matSub X Y` in `StarSpanningLattice m _` is equivalent to `packBitSyndrome m (decodeBitSyndrome m X) = packBitSyndrome m (decodeBitSyndrome m Y)`.
3. **Values of `quotientIndexLog2` (`index_log2_dimensions`).**
   The equalities `quotientIndexLog2 4 = 17`, `quotientIndexLog2 7 = 50`, and `quotientIndexLog2 8 = 65` are proved.

## On "Non-Factoriality" and the Divisibility Obstruction at `m = 8`

In standard algebraic terminology, non-factoriality (failure of unique factorization) means that a ring does not admit unique factorization into irreducible elements. That property is neither stated nor proved in this repository.

What is actually proved (`EvenClifford06Bridge.cl40_16x16_into_starSpanning`) is an obstruction to division by `2` inside the sublattice `InLieLatticeFrom 8 cl40LieGens` on `Mat (2 * 8)`: for every `X : Mat (2 * 8)`, the hypothesis `InLieLatticeFrom 8 cl40LieGens X` implies three statements:

- `StarSpanningLattice 8 _ X`;
- `X != matSmul 2 (F <0, _> <15, _>)`;
- `matSmul 2 X != matSmul 4 (F <0, _> <15, _>)`.

This theorem does not imply the converse inclusion `StarSpanningLattice 8 _ X -> InLieLatticeFrom 8 cl40LieGens X`, membership of `matSmul 4 (F <0, _> <15, _>)` in `InLieLatticeFrom 8 cl40LieGens`, or a classification of the quotient by `InLieLatticeFrom 8 cl40LieGens`.

## Scope and Uncovered Boundaries

- **Covered:** discrete integer checks on `Mat (2 * m)` for `2 <= m`, encoding and comparing cosets modulo `StarSpanningLattice m` via `packBitSyndrome m`, and the one-way inclusion and divisibility obstruction stated above for `cl40LieGens` at `m = 8`.
- **Not covered in [`EvenClifford_06_Bridge.lean`](./EvenClifford_06_Bridge.lean):**
  - real (`R`) and complex (`C`) Lie algebras, continuous groups, and representations;
  - values `m < 2`;
  - including an explicit list-length equality `(packBitSyndrome m ...).length = m * m + 1` or a bijection onto all bit lists of length `m * m + 1` in the type of `exact_quotient_bridge_certificate` (so identifying the exact quotient cardinality as `2 ^ (m * m + 1)` requires a separate check outside this theorem's type);
  - any physical or cryptographic consequences beyond the stated matrix predicates.

## CI Status and Audited Axioms

In the CI run (`3 OK, 0 skipped, 3 total`, commit `16f7b75`), all three files compiled without errors. The `#print axioms` commands in [`EvenClifford_06_Bridge.lean`](./EvenClifford_06_Bridge.lean) reported the following for the six public bridge theorems (and transitively for the lemmas they use):

- `matSub_eq_base`, `index_log2_dimensions` - no axiom dependencies;
- `lattice_three_way_iff`, `skew_coset_iff_packBitSyndrome_decode_eq`, `exact_quotient_bridge_certificate`, `cl40_16x16_into_starSpanning` - `[propext, Classical.choice, Quot.sound]` only.

The dependency trees of these six theorems contain no `sorryAx`, no `Lean.ofReduceBool`, and no custom axioms. Declarations in [`EvenClifford_01a_SumBase.lean`](./EvenClifford_01a_SumBase.lean) and [`EvenClifford_05_ExactQuotient.lean`](./EvenClifford_05_ExactQuotient.lean) not referenced by these six theorems were not separately inspected via `#print axioms` in this file.
