import EvenClifford_01a_SumBase
import EvenClifford_05_ExactQuotient

/-!
# EvenClifford_06_Bridge

Сводный сертификат поверх замороженных модулей `EvenClifford_01a_SumBase` и
`EvenClifford_05_ExactQuotient` (без Mathlib, без `sorry`, без пользовательских
аксиом; `EvenClifford_05_ExactQuotient` уже транзитивно импортирует
`EvenClifford_01a_SumBase`, явный повторный импорт сохранён для наглядности).

1. При `2 ≤ m` связывает в одну эквивалентность три описания решётки:
   остовную звезду `StarSpanningLattice m`, индуктивное замыкание
   `InGeneratedLattice m` и координатный инвариант `InLatticeInv m`.
2. Для кососимметрических матриц `X, Y : Mat (2 * m)` при `2 ≤ m` фиксирует:
   * существование представителя `repMatrix m (decodeBitSyndrome m X)` в том же
     смежном классе по `StarSpanningLattice m`;
   * единственность канонического представителя `repMatrix m b` при
     `canonicalizeSyndrome m b = b`;
   * классификацию смежных классов через битовый код `packBitSyndrome m`
     как на представителях `repMatrix m bᵢ`, так и на произвольных
     кососимметрических матрицах `X, Y`;
   * арифметическое тождество `quotientIndexLog2 m = m * m + 1`.
3. Явно разводит три размерности: `m = 4` (`8 × 8`, `quotientIndexLog2 4 = 17`),
   `m = 7` (`14 × 14`, `quotientIndexLog2 7 = 50`) и `m = 8` (`16 × 16`,
   `quotientIndexLog2 8 = 65`). Для 10 генераторов `cl40LieGens` на `ℤ¹⁶`
   (`m = 8`) утверждается строго одностороннее включение в
   `StarSpanningLattice 8` (обратное включение не утверждается и не
   доказывается).
-/

namespace EvenClifford06Bridge

open EvenClifford01a
open EvenClifford05ExactQuotient

/-- Поэлементная разность в `EvenClifford05ExactQuotient` определенийно
    совпадает с `EvenClifford01a.matSub`. -/
theorem matSub_eq_base {N : Nat} (X Y : Mat N) :
    EvenClifford05ExactQuotient.matSub X Y = EvenClifford01a.matSub X Y :=
  rfl

/-- Тройная эквивалентность описаний решётки при `2 ≤ m`:
    остовная звезда вокруг вершины `0`, полная порождённая решётка Ли и
    координатный инвариант `InLatticeInv m` задают одно и то же множество
    матриц. -/
theorem lattice_three_way_iff (m : Nat) (hm : 2 ≤ m) (X : Mat (2 * m)) :
    (StarSpanningLattice m (by omega) X ↔ InGeneratedLattice m X) ∧
    (InGeneratedLattice m X ↔ InLatticeInv m X) ∧
    (StarSpanningLattice m (by omega) X ↔ InLatticeInv m X) := by
  have hStar : InGeneratedLattice m X ↔ StarSpanningLattice m (by omega) X :=
    inGeneratedLattice_iff_starSpanning m hm X
  have hInv : InGeneratedLattice m X ↔ InLatticeInv m X :=
    inGeneratedLattice_iff_inLatticeInv m hm X
  exact ⟨hStar.symm, hInv, hStar.symm.trans hInv⟩

/-- Классификация смежных классов произвольных кососимметрических матриц
    `X, Y : Mat (2 * m)` при `2 ≤ m` по плоскому битовому коду
    `packBitSyndrome m (decodeBitSyndrome m ·)`. -/
theorem skew_coset_iff_packBitSyndrome_decode_eq (m : Nat) (hm : 2 ≤ m)
    (X Y : Mat (2 * m)) (hX : IsSkew X) (hY : IsSkew Y) :
    StarSpanningLattice m (by omega)
      (EvenClifford05ExactQuotient.matSub X Y) ↔
    packBitSyndrome m (decodeBitSyndrome m X) =
      packBitSyndrome m (decodeBitSyndrome m Y) := by
  rw [← inGeneratedLattice_iff_starSpanning m hm _,
    ← decodeBitSyndrome_eq_iff_coset m hm X Y hX hY,
    ← packBitSyndrome_eq_iff_of_isCanonical m
      (decodeBitSyndrome_isCanonical m X)
      (decodeBitSyndrome_isCanonical m Y)]

/-- Сводная теорема классификации смежных классов при `2 ≤ m`:
    1. Решётки `StarSpanningLattice m` и `InLatticeInv m` совпадают.
    2. Логарифм индекса удовлетворяет `quotientIndexLog2 m = m * m + 1`.
    3. Существование представителя: всякая кососимметрическая матрица `X`
       лежит в одном смежном классе по `StarSpanningLattice m` с
       `repMatrix m (decodeBitSyndrome m X)`.
    4. Единственность представителя: для неподвижных точек
       `canonicalizeSyndrome m` принадлежность разности `repMatrix m b₁` и
       `repMatrix m b₂` решётке `StarSpanningLattice m` влечёт `b₁ = b₂`.
    5. Критерий равенства смежных классов на представителях `repMatrix m bᵢ`
       через `packBitSyndrome m (canonicalizeSyndrome m bᵢ)`.
    6. Критерий равенства смежных классов на произвольных кососимметрических
       матрицах `X, Y` через `packBitSyndrome m (decodeBitSyndrome m ·)`. -/
theorem exact_quotient_bridge_certificate (m : Nat) (hm : 2 ≤ m) :
    (∀ X : Mat (2 * m),
      StarSpanningLattice m (by omega) X ↔ InLatticeInv m X) ∧
    (quotientIndexLog2 m = m * m + 1) ∧
    (∀ X : Mat (2 * m), IsSkew X →
      StarSpanningLattice m (by omega)
        (EvenClifford05ExactQuotient.matSub X
          (repMatrix m (decodeBitSyndrome m X)))) ∧
    (∀ b₁ b₂ : BitSyndrome m,
      canonicalizeSyndrome m b₁ = b₁ →
      canonicalizeSyndrome m b₂ = b₂ →
      StarSpanningLattice m (by omega)
        (EvenClifford05ExactQuotient.matSub (repMatrix m b₁) (repMatrix m b₂)) →
      b₁ = b₂) ∧
    (∀ b₁ b₂ : BitSyndrome m,
      StarSpanningLattice m (by omega)
        (EvenClifford05ExactQuotient.matSub (repMatrix m b₁) (repMatrix m b₂)) ↔
      packBitSyndrome m (canonicalizeSyndrome m b₁) =
        packBitSyndrome m (canonicalizeSyndrome m b₂)) ∧
    (∀ X Y : Mat (2 * m), IsSkew X → IsSkew Y →
      (StarSpanningLattice m (by omega)
        (EvenClifford05ExactQuotient.matSub X Y) ↔
      packBitSyndrome m (decodeBitSyndrome m X) =
        packBitSyndrome m (decodeBitSyndrome m Y))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X
    exact (lattice_three_way_iff m hm X).2.2
  · exact quotientIndexLog2_eq_sq_add_one m (by omega)
  · intro X hX
    exact (inGeneratedLattice_iff_starSpanning m hm _).mp
      (matSub_repMatrix_decode_in_generated m hm X hX)
  · intro b₁ b₂ hb₁ hb₂ hStar
    exact repMatrix_coset_unique m hm hb₁ hb₂
      ((inGeneratedLattice_iff_starSpanning m hm _).mpr hStar)
  · intro b₁ b₂
    exact (inGeneratedLattice_iff_starSpanning m hm _).symm.trans
      (coset_iff_packBitSyndrome_canonicalize_eq m hm b₁ b₂)
  · intro X Y hX hY
    exact skew_coset_iff_packBitSyndrome_decode_eq m hm X Y hX hY

/-- Явное разведение значений `quotientIndexLog2` для трёх обсуждаемых в проекте
    размерностей: `m = 4` (`8 × 8`), `m = 7` (`14 × 14`) и `m = 8` (`16 × 16`). -/
theorem index_log2_dimensions :
    quotientIndexLog2 4 = 17 ∧
    quotientIndexLog2 7 = 50 ∧
    quotientIndexLog2 8 = 65 := by
  refine ⟨?_, cl40_index_log2_eq_50, ?_⟩
  · decide
  · decide

/-- Строго одностороннее включение решётки Ли, порождённой 10 генераторами
    `cl40LieGens` на `ℤ¹⁶` (`2 * 8 = 16`), в `StarSpanningLattice 8` вместе с
    нижней границей неделимости `4 * F_{0, 15}` на `2`. Обратное включение
    не утверждается и не следует из этой теоремы. -/
theorem cl40_16x16_into_starSpanning {X : Mat (2 * 8)}
    (hL : InLieLatticeFrom 8 cl40LieGens X) :
    StarSpanningLattice 8 (by omega) X ∧
    X ≠ matSmul 2 (F ⟨0, by omega⟩ ⟨15, by omega⟩) ∧
    matSmul 2 X ≠ matSmul 4 (F ⟨0, by omega⟩ ⟨15, by omega⟩) := by
  have hInv : InLatticeInv 8 X :=
    inLieLatticeFrom_subset_inv 8 cl40LieGens cl40LieGens_inLatticeInv hL
  have hStar : StarSpanningLattice 8 (by omega) X :=
    (lattice_three_way_iff 8 (by omega) X).2.2.mpr hInv
  have hLow := cl40_lie_lattice_lower_bound hL
  exact ⟨hStar, hLow.1, hLow.2⟩

end EvenClifford06Bridge
#print axioms EvenClifford06Bridge.matSub_eq_base
#print axioms EvenClifford06Bridge.lattice_three_way_iff
#print axioms EvenClifford06Bridge.skew_coset_iff_packBitSyndrome_decode_eq
#print axioms EvenClifford06Bridge.exact_quotient_bridge_certificate
#print axioms EvenClifford06Bridge.index_log2_dimensions
#print axioms EvenClifford06Bridge.cl40_16x16_into_starSpanning
