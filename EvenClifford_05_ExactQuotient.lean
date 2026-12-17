import EvenClifford_01a_SumBase

/-!
# EvenClifford_05_ExactQuotient

Чистое ядро Lean 4 (без Mathlib, без `sorry`, без пользовательских `axiom`)
поверх `EvenClifford_01a_SumBase`:

1. **Внедиагональные двумерные блоки** (`offdiag_pair_in_generated`):
   для `x ≠ y`, `y ≠ comp x` и `a, b : Int` с `(a - b) % 2 = 0` матрица
   `a * F x y + b * F (comp x) (comp y)` принадлежит `InGeneratedLattice m`.
2. **Антидиагональная подрешётка** (`two_K_sub_two_K_in_generated`,
   `even_antidiag_reduced_to_K0`, `even_antidiag_sum_in_generated`):
   всякая сумма `∑_{u < m} (2 * k u) * K u` с `(∑_{u < m} k u) % 2 = 0`
   (условия `d_u ∈ 2ℤ` и `∑_{u < m} (d_u / 2) ∈ 2ℤ`) принадлежит
   `InGeneratedLattice m` при всех `m ≥ 2`.
3. **Глобальная эквивалентность** (`inGeneratedLattice_iff_inLatticeInv`):
   для любого `m ≥ 2` и любой `X : Mat (2 * m)`:
   `InGeneratedLattice m X ↔ InLatticeInv m X`,
   а также следствие `four_skew_in_generated`: для любой кососимметрической
   `X` выполнено `InGeneratedLattice m (matSmul 4 X)`.
4. **Координатный синдром, каноническое сечение и арифметика индекса**
   (`SyndromeData`, `syndromeOf`, `quotientIndexLog2`,
   `quotientIndexLog2_eq_sq_add_one`, `cl40_index_log2_eq_50`,
   `syndromeOf_zero_iff_inGenerated`, `coset_eq_iff_syndromeOf_eq`,
   `BitSyndrome`, `canonicalizeSyndrome`, `decodeBitSyndrome`, `repMatrix`,
   `decodeBitSyndrome_eq_iff_coset`, `decodeBitSyndrome_repMatrix`,
   `matSub_repMatrix_decode_in_generated`, `repMatrix_coset_unique`):
   `SyndromeData m` хранит `pairDiff x y = (X x y - X (comp x) (comp y)) % 2`,
   `antiMod2 u = X u (comp u) % 2` и `tauMod4 = tauM m X % 4`.
   На кососимметрических матрицах при `m ≥ 2` зануление `syndromeOf m X`
   равносильно `InGeneratedLattice m X`, равенство `syndromeOf m X = syndromeOf m Y`
   равносильно принадлежности разности смежному классу, а пара
   `(decodeBitSyndrome m, repMatrix m)` задаёт существование и единственность
   канонического представителя для нормализованных `BitSyndrome m`
   (ранний слой `witnessMatrix` / `InvariantDiff` сохранён для совместимости).
5. **Граница применимости**: модуль относится к базовой бесточечной инволюции
   `comp` без смены знака на антидиагонали (`sω = 1`, чётное число отрицательных
   квадратов `q`); смешанные сигнатуры `Cl(p, q)` с нечётным `q` (`sω = -1`)
   сюда не входят. Отождествление сжатой целочисленной решётки Ли `Cl(4, 0)` с
   `InGeneratedLattice 7` доказано в `Bridge14.compressed_iff_paired`; для
   высших чётных `n ≥ 6` (`m = 2^(n-1) - 1`) равенство требует отдельной
   проверки целочисленного порождения звёздных рёбер `H (±1) 0 v` без потерь
   множителя `2`.
-/


namespace EvenClifford05ExactQuotient

open EvenClifford01a

/-- Разность двух матриц принадлежит `InGeneratedLattice m`. -/
theorem matSub_in_generated (m : Nat) {A B : Mat (2 * m)}
    (hA : InGeneratedLattice m A) (hB : InGeneratedLattice m B) :
    InGeneratedLattice m (matSub A B) := by
  have h : matSub A B = matAdd A (matSmul (-1) B) := by
    funext i j
    unfold matSub matAdd matSmul
    rw [Int.neg_mul, Int.one_mul]
    omega
  rw [h]
  exact InGeneratedLattice.add hA (InGeneratedLattice.smul (-1) hB)

/-- Нулевая матрица принадлежит `InGeneratedLattice m` при `m ≥ 2`. -/
theorem matZero_in_generated (m : Nat) (hm : 2 ≤ m) :
    InGeneratedLattice m (fun _ _ => 0) := by
  have h0 : (fun _ _ : Fin (2 * m) => (0 : Int)) =
      matSmul 0 (matSmul 4 (K ⟨0, by omega⟩)) := by
    funext i j
    unfold matSmul
    exact (Int.zero_mul _).symm
  rw [h0]
  exact InGeneratedLattice.smul 0 (four_Kx_in_generated_lattice m hm ⟨0, by omega⟩)

/-- Достаточность на произвольном внедиагональном двумерном блоке `(x, y)`
    (`y ≠ comp x`; при `x = y` обе матрицы `F` нулевые и утверждение тривиально):
    если `(a - b) % 2 = 0`, то `a * F x y + b * F (comp x) (comp y)` принадлежит
    `InGeneratedLattice m`. -/
theorem offdiag_pair_in_generated (m : Nat) (x y : Fin (2 * m))
    (hycx : y ≠ comp x) (a b : Int) (hpar : (a - b) % 2 = 0) :
    InGeneratedLattice m
      (matAdd (matSmul a (F x y)) (matSmul b (F (comp x) (comp y)))) := by
  let q : Int := (a - b) / 2
  have hq : a = b + q * 2 := by
    dsimp only [q]
    omega
  have hcomb : InGeneratedLattice m
      (matAdd (matSmul b (H 1 x y)) (matSmul q (matSmul 2 (F x y)))) :=
    InGeneratedLattice.add
      (InGeneratedLattice.smul b (InGeneratedLattice.gen_plus x y hycx))
      (InGeneratedLattice.smul q (two_F_in_generated_lattice m x y hycx))
  have heq :
      matAdd (matSmul b (H 1 x y)) (matSmul q (matSmul 2 (F x y))) =
      matAdd (matSmul a (F x y)) (matSmul b (F (comp x) (comp y))) := by
    funext i j
    have hH : H 1 x y i j = F x y i j + F (comp x) (comp y) i j := by
      unfold H matAdd matSmul
      rw [Int.one_mul (F (comp x) (comp y) i j)]
    unfold matAdd matSmul
    rw [hH, hq,
        Int.mul_add b (F x y i j) (F (comp x) (comp y) i j),
        Int.add_mul b (q * 2) (F x y i j),
        Int.mul_assoc q 2 (F x y i j)]
    omega
  rwa [← heq]

/-- Разностное соотношение на антидиагонали: при `x ≠ y` и `x ≠ comp y`
    (что автоматически возможно лишь при `m ≥ 2`) элемент `2 * K x - 2 * K y`
    лежит в `InGeneratedLattice m`. -/
theorem two_K_sub_two_K_in_generated (m : Nat)
    (x y : Fin (2 * m)) (hxy : x ≠ y) (hxyc : x ≠ comp y) :
    InGeneratedLattice m (matSub (matSmul 2 (K x)) (matSmul 2 (K y))) := by
  have hycx : y ≠ comp x := fun h => by
    have h' := congrArg comp h
    rw [comp_comp] at h'
    exact hxyc h'.symm
  have hyccx : comp x ≠ comp y := fun h => hxy (comp_inj h)
  have h1 : InGeneratedLattice m (H 1 x y) := InGeneratedLattice.gen_plus x y hycx
  have h2 : InGeneratedLattice m (H (-1) y (comp x)) :=
    InGeneratedLattice.gen_minus y (comp x) hyccx
  have hbr : InGeneratedLattice m (bracket (H 1 x y) (H (-1) y (comp x))) :=
    InGeneratedLattice.bracket h1 h2
  have heq : bracket (H 1 x y) (H (-1) y (comp x)) =
      matSub (matSmul 2 (K x)) (matSmul 2 (K y)) := by
    funext i j
    rw [bracket_H_opp (by omega : (2 * m) % 2 = 0) 1 (-1) x y hxy hxyc i j]
    unfold matAdd matSub matSmul
    have hpos : (1 : Int) - 1 * (-1) = 2 := by omega
    have hneg : (-1 : Int) - 1 = -2 := by omega
    rw [hpos, hneg, Int.neg_mul]
    omega
  rwa [← heq]

/-- Для любых `u, v < m` при `m ≥ 2` разность `2 * K u - 2 * K v` лежит в
    `InGeneratedLattice m`. -/
theorem two_K_diff_lt_m_in_generated (m : Nat) (hm : 2 ≤ m)
    (u v : Nat) (hu : u < m) (hv : v < m) :
    InGeneratedLattice m
      (matSub (matSmul 2 (K (⟨u, by omega⟩ : Fin (2 * m))))
              (matSmul 2 (K (⟨v, by omega⟩ : Fin (2 * m))))) := by
  let xu : Fin (2 * m) := ⟨u, by omega⟩
  let xv : Fin (2 * m) := ⟨v, by omega⟩
  change InGeneratedLattice m (matSub (matSmul 2 (K xu)) (matSmul 2 (K xv)))
  by_cases huv : u = v
  · subst huv
    have hz : matSub (matSmul 2 (K xu)) (matSmul 2 (K xu)) = (fun _ _ => 0) := by
      funext i j
      unfold matSub
      exact Int.sub_self _
    rw [hz]
    exact matZero_in_generated m hm
  · have hne : xu ≠ xv := fun h => huv (congrArg Fin.val h)
    have hnec : xu ≠ comp xv := by
      intro h
      have hval : xu.val = (comp xv).val := congrArg Fin.val h
      have hcomp : (comp xv).val = 2 * m - 1 - v := by simp [xv, comp]
      dsimp only [xu] at hval
      omega
    exact two_K_sub_two_K_in_generated m xu xv hne hnec

/-- Частичная антидиагональная сумма `∑_{u < r} c u * K u`. -/
def antidiagSum (m : Nat) (c : Nat → Int) : Nat → Mat (2 * m)
  | 0 => fun _ _ => 0
  | r + 1 =>
    if hr : r < m then
      matAdd (antidiagSum m c r) (matSmul (c r) (K ⟨r, by omega⟩))
    else
      antidiagSum m c r

/-- Редукция антидиагональной суммы к базовому элементу `K 0`:
    для любого `r ≤ m` разность
    `∑_{u < r} (2 * k u) * K u - (2 * ∑_{u < r} k u) * K 0`
    принадлежит `InGeneratedLattice m`. -/
theorem even_antidiag_reduced_to_K0 (m : Nat) (hm : 2 ≤ m) (k : Nat → Int) :
    ∀ r, r ≤ m →
      InGeneratedLattice m
        (matSub (antidiagSum m (fun u => 2 * k u) r)
                (matSmul (2 * sumNat r k) (K ⟨0, by omega⟩)))
  | 0, _ => by
    have hz : matSub (antidiagSum m (fun u => 2 * k u) 0)
        (matSmul (2 * sumNat 0 k) (K ⟨0, by omega⟩)) = (fun _ _ => 0) := by
      funext i j
      unfold antidiagSum matSub matSmul sumNat
      rw [Int.mul_zero, Int.zero_mul]
      exact Int.sub_self 0
    rw [hz]
    exact matZero_in_generated m hm
  | r + 1, hr => by
    have hrm : r < m := by omega
    let kr : Fin (2 * m) := ⟨r, by omega⟩
    let k0 : Fin (2 * m) := ⟨0, by omega⟩
    have ih : InGeneratedLattice m
        (matSub (antidiagSum m (fun u => 2 * k u) r)
                (matSmul (2 * sumNat r k) (K k0))) :=
      even_antidiag_reduced_to_K0 m hm k r (by omega)
    have hdiff : InGeneratedLattice m
        (matSub (matSmul 2 (K kr)) (matSmul 2 (K k0))) :=
      two_K_diff_lt_m_in_generated m hm r 0 hrm (by omega)
    have hstep := InGeneratedLattice.add ih (InGeneratedLattice.smul (k r) hdiff)
    have heq :
        matAdd
          (matSub (antidiagSum m (fun u => 2 * k u) r)
                  (matSmul (2 * sumNat r k) (K k0)))
          (matSmul (k r)
            (matSub (matSmul 2 (K kr)) (matSmul 2 (K k0)))) =
        matSub (antidiagSum m (fun u => 2 * k u) (r + 1))
               (matSmul (2 * sumNat (r + 1) k) (K ⟨0, by omega⟩)) := by
      funext i j
      have hanti :
          antidiagSum m (fun u => 2 * k u) (r + 1) i j =
          antidiagSum m (fun u => 2 * k u) r i j + (2 * k r) * K kr i j := by
        rw [antidiagSum, dite_eq_left hrm]
        rfl
      have hsum : sumNat (r + 1) k = sumNat r k + k r := by
        simp only [sumNat]
      unfold matAdd matSub matSmul
      rw [hanti, hsum]
      change
        (antidiagSum m (fun u => 2 * k u) r i j - (2 * sumNat r k) * K k0 i j) +
          k r * (2 * K kr i j - 2 * K k0 i j) =
        (antidiagSum m (fun u => 2 * k u) r i j + (2 * k r) * K kr i j) -
          (2 * (sumNat r k + k r)) * K k0 i j
      have hm1 : k r * (2 * K kr i j) = (2 * k r) * K kr i j := by
        rw [(Int.mul_assoc (k r) 2 (K kr i j)).symm, Int.mul_comm (k r) 2]
      have hm2 : k r * (2 * K k0 i j) = (2 * k r) * K k0 i j := by
        rw [(Int.mul_assoc (k r) 2 (K k0 i j)).symm, Int.mul_comm (k r) 2]
      rw [Int.mul_sub (k r) (2 * K kr i j) (2 * K k0 i j),
          hm1, hm2,
          Int.mul_add 2 (sumNat r k) (k r),
          Int.add_mul (2 * sumNat r k) (2 * k r) (K k0 i j)]
      omega
    rwa [← heq]

/-- Достаточность на антидиагонали: если сумма коэффициентов `∑_{u < m} k u`
    чётна, то `∑_{u < m} (2 * k u) * K u ∈ InGeneratedLattice m`. -/
theorem even_antidiag_sum_in_generated (m : Nat) (hm : 2 ≤ m)
    (k : Nat → Int) (hsum : sumNat m k % 2 = 0) :
    InGeneratedLattice m (antidiagSum m (fun u => 2 * k u) m) := by
  let s : Int := sumNat m k
  let k0 : Fin (2 * m) := ⟨0, by omega⟩
  have hred : InGeneratedLattice m
      (matSub (antidiagSum m (fun u => 2 * k u) m) (matSmul (2 * s) (K k0))) :=
    even_antidiag_reduced_to_K0 m hm k m (Nat.le_refl m)
  have hq : 2 * s = (s / 2) * 4 := by
    dsimp only [s]
    omega
  have hK0 : InGeneratedLattice m (matSmul (2 * s) (K k0)) := by
    have hmat : matSmul (2 * s) (K k0) = matSmul (s / 2) (matSmul 4 (K k0)) := by
      funext i j
      unfold matSmul
      rw [hq, Int.mul_assoc (s / 2) 4 (K k0 i j)]
    rw [hmat]
    exact InGeneratedLattice.smul (s / 2) (four_Kx_in_generated_lattice m hm k0)
  have hcomb := InGeneratedLattice.add hred hK0
  have heq :
      matAdd
        (matSub (antidiagSum m (fun u => 2 * k u) m) (matSmul (2 * s) (K k0)))
        (matSmul (2 * s) (K k0)) =
      antidiagSum m (fun u => 2 * k u) m := by
    funext i j
    unfold matAdd matSub
    omega
  rwa [← heq]

/-- Канонический представитель пары `{x, comp x}` в нижней половине `[0, m)`. -/
def pairRep (m : Nat) (x : Fin (2 * m)) : Nat :=
  if x.val < m then x.val else 2 * m - 1 - x.val

/-- Вклад одной неупорядоченной пары орбит `0 ≤ u < v < m`:
    два независимых двумерных блока `{F(u, v), F(comp u, comp v)}` и
    `{F(u, comp v), F(comp u, v)}`. -/
def offdiagBlock (m : Nat) (X : Mat (2 * m)) (u v : Nat) : Mat (2 * m) :=
  if hu : u < m then
    if hv : v < m then
      let xu : Fin (2 * m) := ⟨u, by omega⟩
      let xv : Fin (2 * m) := ⟨v, by omega⟩
      matAdd
        (matAdd (matSmul (X xu xv) (F xu xv))
                (matSmul (X (comp xu) (comp xv)) (F (comp xu) (comp xv))))
        (matAdd (matSmul (X xu (comp xv)) (F xu (comp xv)))
                (matSmul (X (comp xu) xv) (F (comp xu) xv)))
    else fun _ _ => 0
  else fun _ _ => 0

/-- Конечная сумма первых `k` матриц `f 0 + ... + f (k - 1)`. -/
def sumMat (m : Nat) : Nat → (Nat → Mat (2 * m)) → Mat (2 * m)
  | 0, _ => fun _ _ => 0
  | k + 1, f => matAdd (sumMat m k f) (f k)

theorem sumMat_in_generated (m : Nat) (hm : 2 ≤ m) (k : Nat) (f : Nat → Mat (2 * m))
    (hf : ∀ r, r < k → InGeneratedLattice m (f r)) :
    InGeneratedLattice m (sumMat m k f) := by
  induction k with
  | zero => exact matZero_in_generated m hm
  | succ n ih =>
    exact InGeneratedLattice.add
      (ih (fun r hr => hf r (Nat.lt_succ_of_lt hr)))
      (hf n (Nat.lt_succ_self n))

theorem sumMat_apply (m : Nat) (k : Nat) (f : Nat → Mat (2 * m)) (i j : Fin (2 * m)) :
    sumMat m k f i j = sumNat k (fun r => f r i j) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    unfold sumMat matAdd
    rw [ih]
    simp only [sumNat]

/-- Полная сборка матрицы `X` из внедиагональных блоков `0 ≤ u < v < m`
    и антидиагональной суммы `0 ≤ u < m`. -/
def reconstructFromBlocks (m : Nat) (X : Mat (2 * m)) : Mat (2 * m) :=
  let off := sumMat m m (fun v => sumMat m v (fun u => offdiagBlock m X u v))
  let anti := antidiagSum m
    (fun u => if hu : u < m then X ⟨u, by omega⟩ (comp ⟨u, by omega⟩) else 0) m
  matAdd off anti

theorem antidiagSum_apply (m : Nat) (c : Nat → Int) (r : Nat) (hr : r ≤ m)
    (i j : Fin (2 * m)) :
    antidiagSum m c r i j =
      sumNat r (fun u => if hu : u < m then c u * K ⟨u, by omega⟩ i j else 0) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    have hkm : k < m := by omega
    rw [antidiagSum, dite_eq_left hkm]
    unfold matAdd matSmul
    rw [ih (by omega)]
    simp only [sumNat]
    rw [dite_eq_left hkm]

/-- Для `u < v < m` внедиагональный блок лежит в `InGeneratedLattice m`,
    если обе пары коэффициентов имеют одинаковую чётность. -/
theorem offdiagBlock_in_generated (m : Nat) (X : Mat (2 * m))
    (u v : Nat) (huv : u < v) (hvm : v < m)
    (hSame : (X ⟨u, by omega⟩ ⟨v, by omega⟩ -
              X (comp ⟨u, by omega⟩) (comp ⟨v, by omega⟩)) % 2 = 0)
    (hCross : (X ⟨u, by omega⟩ (comp ⟨v, by omega⟩) -
               X (comp ⟨u, by omega⟩) ⟨v, by omega⟩) % 2 = 0) :
    InGeneratedLattice m (offdiagBlock m X u v) := by
  have hum : u < m := by omega
  let xu : Fin (2 * m) := ⟨u, by omega⟩
  let xv : Fin (2 * m) := ⟨v, by omega⟩
  have h1 : xv ≠ comp xu := by
    intro h
    have hv := congrArg Fin.val h
    have hc : (comp xu).val = 2 * m - 1 - u := by simp [xu, comp]
    dsimp only [xv] at hv
    omega
  have h2 : comp xv ≠ comp xu := fun h => by
    have hv := congrArg Fin.val (comp_inj h)
    dsimp only [xu, xv] at hv
    omega
  have p1 := offdiag_pair_in_generated m xu xv h1
    (X xu xv) (X (comp xu) (comp xv)) hSame
  have p2 := offdiag_pair_in_generated m xu (comp xv) h2
    (X xu (comp xv)) (X (comp xu) xv) hCross
  rw [comp_comp xv] at p2
  rw [offdiagBlock, dite_eq_left hum, dite_eq_left hvm]
  dsimp only
  exact InGeneratedLattice.add p1 p2

/-- Явная кусочная формула для `F a b i j` при `a ≠ b`. -/
theorem F_apply_of_ne {N : Nat} (a b i j : Fin N) (hab : a ≠ b) :
    F a b i j =
      if a = i ∧ b = j then 1
      else if b = i ∧ a = j then -1
      else 0 := by
  have ht1 : b2i ((a != b) && (a == i) && (b == j)) =
      if a = i ∧ b = j then 1 else 0 := by
    rw [fin_bne_true hab]
    by_cases hai : a = i <;> by_cases hbj : b = j
    · rw [fin_beq_true hai, fin_beq_true hbj, ite_eq_left ⟨hai, hbj⟩]; rfl
    · rw [fin_beq_true hai, fin_beq_false hbj, ite_eq_right (fun h => hbj h.2)]; rfl
    · rw [fin_beq_false hai, fin_beq_true hbj, ite_eq_right (fun h => hai h.1)]; rfl
    · rw [fin_beq_false hai, fin_beq_false hbj, ite_eq_right (fun h => hai h.1)]; rfl
  have ht2 : b2i ((a != b) && (b == i) && (a == j)) =
      if b = i ∧ a = j then 1 else 0 := by
    rw [fin_bne_true hab]
    by_cases hbi : b = i <;> by_cases haj : a = j
    · rw [fin_beq_true hbi, fin_beq_true haj, ite_eq_left ⟨hbi, haj⟩]; rfl
    · rw [fin_beq_true hbi, fin_beq_false haj, ite_eq_right (fun h => haj h.2)]; rfl
    · rw [fin_beq_false hbi, fin_beq_true haj, ite_eq_right (fun h => hbi h.1)]; rfl
    · rw [fin_beq_false hbi, fin_beq_false haj, ite_eq_right (fun h => hbi h.1)]; rfl
  unfold F
  rw [ht1, ht2]
  by_cases h1 : a = i ∧ b = j
  · have h2 : ¬ (b = i ∧ a = j) := fun h => hab (h1.1.trans h.1.symm)
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1]
    omega
  · by_cases h2 : b = i ∧ a = j
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
      omega
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]
      omega


/-- Для кососимметрической `X` и `a ≠ b` произведение `X a b * F a b i j`
    равно `X i j` на неупорядоченной паре `{a, b}` и `0` вне её. -/
theorem smul_F_apply_skew {N : Nat} (X : Mat N) (hSkew : IsSkew X)
    (a b i j : Fin N) (hab : a ≠ b) :
    X a b * F a b i j =
      if (a = i ∧ b = j) ∨ (b = i ∧ a = j) then X i j else 0 := by
  rw [F_apply_of_ne a b i j hab]
  by_cases h1 : a = i ∧ b = j
  · rcases h1 with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left (Or.inl ⟨rfl, rfl⟩), Int.mul_one]
  · by_cases h2 : b = i ∧ a = j
    · rcases h2 with ⟨rfl, rfl⟩
      rw [ite_eq_right h1, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left (Or.inr ⟨rfl, rfl⟩),
          Int.mul_neg_one]
      have hs := hSkew b a
      omega
    · have hnot : ¬ ((a = i ∧ b = j) ∨ (b = i ∧ a = j)) := by
        rintro (ha | hb)
        · exact h1 ha
        · exact h2 hb
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hnot, Int.mul_zero]

/-- Представитель `pairRep m x` равен `r < m` тогда и только тогда, когда
    `x = ⟨r, _⟩` или `x = comp ⟨r, _⟩`. -/
theorem pairRep_eq_iff (m : Nat) (x : Fin (2 * m)) (r : Nat) (hr : r < m) :
    pairRep m x = r ↔
      x = (⟨r, by omega⟩ : Fin (2 * m)) ∨ x = comp ⟨r, by omega⟩ := by
  unfold pairRep
  constructor
  · intro h
    by_cases hxm : x.val < m
    · rw [ite_eq_left hxm] at h
      exact Or.inl (Fin.ext h)
    · rw [ite_eq_right hxm] at h
      refine Or.inr (Fin.ext ?_)
      dsimp only [comp]
      omega
  · rintro (rfl | rfl)
    · exact ite_eq_left hr
    · rw [ite_eq_right (by dsimp only [comp]; omega)]
      dsimp only [comp]
      omega
/-- Для `u < v < m` и кососимметрической `X` блок `offdiagBlock m X u v i j`
    равен `X i j` ровно тогда, когда неупорядоченная пара `{pairRep m i, pairRep m j}`
    совпадает с `{u, v}`, и `0` иначе. -/
theorem offdiagBlock_apply_skew (m : Nat) (X : Mat (2 * m)) (hSkew : IsSkew X)
    (u v : Nat) (huv : u < v) (hvm : v < m) (i j : Fin (2 * m)) :
    offdiagBlock m X u v i j =
      if (pairRep m i = u ∧ pairRep m j = v) ∨ (pairRep m i = v ∧ pairRep m j = u)
      then X i j else 0 := by
  have hum : u < m := by omega
  let xu : Fin (2 * m) := ⟨u, by omega⟩
  let xv : Fin (2 * m) := ⟨v, by omega⟩
  have hne1 : xu ≠ xv := fun h => by
    have hv := congrArg Fin.val h; dsimp only [xu, xv] at hv; omega
  have hne2 : comp xu ≠ comp xv := fun h => hne1 (comp_inj h)
  have hne3 : xu ≠ comp xv := fun h => by
    have hv := congrArg Fin.val h; dsimp only [xu, xv, comp] at hv; omega
  have hne4 : comp xu ≠ xv := fun h => by
    have hv := congrArg Fin.val h; dsimp only [xu, xv, comp] at hv; omega
  have hdisj : ∀ (a b : Fin (2 * m)),
      (a = xu ∨ a = comp xu) → (b = xv ∨ b = comp xv) → a ≠ b := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact hne1
    · exact hne3
    · exact hne4
    · exact hne2
  have hstep : ∀ (a b : Fin (2 * m)),
      (a = xu ∨ a = comp xu) → (b = xv ∨ b = comp xv) →
      X a b * F a b i j =
        if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then X i j else 0 := by
    intro a b ha hb
    rw [smul_F_apply_skew X hSkew a b i j (hdisj a b ha hb)]
    have hiff : ((a = i ∧ b = j) ∨ (b = i ∧ a = j)) ↔
        ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
      constructor <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    by_cases h : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h]
  rw [offdiagBlock, dite_eq_left hum, dite_eq_left hvm]
  dsimp only [matAdd, matSmul]
  rw [hstep xu xv (Or.inl rfl) (Or.inl rfl),
      hstep (comp xu) (comp xv) (Or.inr rfl) (Or.inr rfl),
      hstep xu (comp xv) (Or.inl rfl) (Or.inr rfl),
      hstep (comp xu) xv (Or.inr rfl) (Or.inl rfl)]
  have hpi_u := pairRep_eq_iff m i u hum
  have hpi_v := pairRep_eq_iff m i v hvm
  have hpj_u := pairRep_eq_iff m j u hum
  have hpj_v := pairRep_eq_iff m j v hvm
  have hcu_ne : xu ≠ comp xu := (comp_ne_self (by omega : (2 * m) % 2 = 0) xu).symm
  have hcv_ne : xv ≠ comp xv := (comp_ne_self (by omega : (2 * m) % 2 = 0) xv).symm
  have honly : ∀ (a0 b0 a b : Fin (2 * m)),
      (a0 = xu ∨ a0 = comp xu) → (b0 = xv ∨ b0 = comp xv) →
      (a = xu ∨ a = comp xu) → (b = xv ∨ b = comp xv) →
      ((i = a0 ∧ j = b0) ∨ (i = b0 ∧ j = a0)) →
      (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then X i j else 0) =
        if a = a0 ∧ b = b0 then X i j else 0 := by
    intro a0 b0 a b ha0 hb0 ha hb h0
    by_cases heq : a = a0 ∧ b = b0
    · rcases heq with ⟨rfl, rfl⟩
      rw [ite_eq_left h0, ite_eq_left ⟨rfl, rfl⟩]
    · rw [ite_eq_right heq, ite_eq_right]
      rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
      · rcases h0 with ⟨hi0, hj0⟩ | ⟨hi0, hj0⟩
        · exact heq ⟨hi.symm.trans hi0, hj.symm.trans hj0⟩
        · exact hdisj a b0 ha hb0 (hi.symm.trans hi0)
      · rcases h0 with ⟨hi0, hj0⟩ | ⟨hi0, hj0⟩
        · exact hdisj a0 b ha0 hb (hi0.symm.trans hi)
        · exact heq ⟨hj.symm.trans hj0, hi.symm.trans hi0⟩
  by_cases hhit :
      (pairRep m i = u ∧ pairRep m j = v) ∨ (pairRep m i = v ∧ pairRep m j = u)
  · rw [ite_eq_left hhit]
    obtain ⟨a0, b0, ha0, hb0, h0⟩ :
        ∃ a0 b0 : Fin (2 * m),
          (a0 = xu ∨ a0 = comp xu) ∧ (b0 = xv ∨ b0 = comp xv) ∧
          ((i = a0 ∧ j = b0) ∨ (i = b0 ∧ j = a0)) := by
      rcases hhit with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact ⟨i, j, hpi_u.mp hi, hpj_v.mp hj, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨j, i, hpj_u.mp hj, hpi_v.mp hi, Or.inr ⟨rfl, rfl⟩⟩
    rw [honly a0 b0 xu xv ha0 hb0 (Or.inl rfl) (Or.inl rfl) h0,
        honly a0 b0 (comp xu) (comp xv) ha0 hb0 (Or.inr rfl) (Or.inr rfl) h0,
        honly a0 b0 xu (comp xv) ha0 hb0 (Or.inl rfl) (Or.inr rfl) h0,
        honly a0 b0 (comp xu) xv ha0 hb0 (Or.inr rfl) (Or.inl rfl) h0]
    rcases ha0 with ha0 | ha0 <;> rcases hb0 with hb0 | hb0 <;> rw [ha0, hb0]
    · rw [ite_eq_left ⟨rfl, rfl⟩,
          ite_eq_right (fun h => hcu_ne h.1.symm),
          ite_eq_right (fun h => hcv_ne h.2.symm),
          ite_eq_right (fun h => hcu_ne h.1.symm)]
      omega
    · rw [ite_eq_right (fun h => hcv_ne h.2),
          ite_eq_right (fun h => hcu_ne h.1.symm),
          ite_eq_left ⟨rfl, rfl⟩,
          ite_eq_right (fun h => hcu_ne h.1.symm)]
      omega
    · rw [ite_eq_right (fun h => hcu_ne h.1),
          ite_eq_right (fun h => hcv_ne h.2.symm),
          ite_eq_right (fun h => hcu_ne h.1),
          ite_eq_left ⟨rfl, rfl⟩]
      omega
    · rw [ite_eq_right (fun h => hcu_ne h.1),
          ite_eq_left ⟨rfl, rfl⟩,
          ite_eq_right (fun h => hcu_ne h.1),
          ite_eq_right (fun h => hcv_ne h.2)]
      omega
  · rw [ite_eq_right hhit]
    have hz : ∀ (a b : Fin (2 * m)),
        (a = xu ∨ a = comp xu) → (b = xv ∨ b = comp xv) →
        ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
      rintro a b ha hb (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hhit (Or.inl ⟨hpi_u.mpr ha, hpj_v.mpr hb⟩)
      · exact hhit (Or.inr ⟨hpi_v.mpr hb, hpj_u.mpr ha⟩)
    rw [ite_eq_right (hz xu xv (Or.inl rfl) (Or.inl rfl)),
        ite_eq_right (hz (comp xu) (comp xv) (Or.inr rfl) (Or.inr rfl)),
        ite_eq_right (hz xu (comp xv) (Or.inl rfl) (Or.inr rfl)),
        ite_eq_right (hz (comp xu) xv (Or.inr rfl) (Or.inl rfl))]
    omega
/-- Представитель `pairRep m x` всегда строго меньше `m`. -/
theorem pairRep_lt (m : Nat) (x : Fin (2 * m)) :
    pairRep m x < m := by
  unfold pairRep
  by_cases hxm : x.val < m
  · rw [ite_eq_left hxm]
    exact hxm
  · rw [ite_eq_right hxm]
    omega

/-- Инволюция `comp` сохраняет канонического представителя `pairRep m`. -/
theorem pairRep_comp (m : Nat) (x : Fin (2 * m)) :
    pairRep m (comp x) = pairRep m x := by
  have hlt : pairRep m x < m := pairRep_lt m x
  have hiff := (pairRep_eq_iff m x (pairRep m x) hlt).mp rfl
  refine (pairRep_eq_iff m (comp x) (pairRep m x) hlt).mpr ?_
  rcases hiff with hx | hx
  · exact Or.inr (congrArg comp hx)
  · left
    have hc := congrArg comp hx
    rw [comp_comp] at hc
    exact hc


/-- Сумма `sumNat k f` равна `0`, если все слагаемые при `r < k` равны `0`. -/
theorem sumNat_eq_zero_of_all_zero (k : Nat) (f : Nat → Int)
    (hf : ∀ r, r < k → f r = 0) : sumNat k f = 0 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun r hr => hf r (Nat.lt_succ_of_lt hr)),
        hf n (Nat.lt_succ_self n), Int.add_zero]

/-- Если `a < b < m` и неупорядоченная пара `{pairRep m i, pairRep m j}`
    совпадает с `{a, b}`, то двойная сумма `off` равна `X i j`. -/
private theorem offdiag_sum_hit (m : Nat) (X : Mat (2 * m)) (hSkew : IsSkew X)
    (i j : Fin (2 * m)) (a b : Nat) (hab : a < b) (hbm : b < m)
    (hpair : (pairRep m i = a ∧ pairRep m j = b) ∨
             (pairRep m i = b ∧ pairRep m j = a)) :
    sumNat m (fun v => sumNat v (fun u => offdiagBlock m X u v i j)) = X i j := by
  rw [sumNat_single m b _ hbm]
  · rw [sumNat_single b a _ hab]
    · rw [offdiagBlock_apply_skew m X hSkew a b hab hbm i j, ite_eq_left hpair]
    · intro u hu hua
      rw [offdiagBlock_apply_skew m X hSkew u b hu hbm i j, ite_eq_right]
      rintro (⟨hi, hj⟩ | ⟨hi, hj⟩) <;> rcases hpair with ⟨hpa, hpb⟩ | ⟨hpb, hpa⟩ <;> omega
  · intro v hv hvb
    apply sumNat_eq_zero_of_all_zero
    intro u hu
    rw [offdiagBlock_apply_skew m X hSkew u v hu hv i j, ite_eq_right]
    rintro (⟨hi, hj⟩ | ⟨hi, hj⟩) <;> rcases hpair with ⟨hpa, hpb⟩ | ⟨hpb, hpa⟩ <;> omega

/-- Двойная сумма по `0 ≤ u < v < m` от `offdiagBlock m X u v i j`
    равна `X i j` при `pairRep m i ≠ pairRep m j` и `0` при равенстве. -/
theorem offdiag_sum_apply_skew (m : Nat) (X : Mat (2 * m)) (hSkew : IsSkew X)
    (i j : Fin (2 * m)) :
    sumMat m m (fun v => sumMat m v (fun u => offdiagBlock m X u v)) i j =
      if pairRep m i ≠ pairRep m j then X i j else 0 := by
  rw [sumMat_apply]
  have hinner : ∀ v, v < m →
      sumMat m v (fun u => offdiagBlock m X u v) i j =
        sumNat v (fun u => offdiagBlock m X u v i j) :=
    fun v _ => sumMat_apply m v (fun u => offdiagBlock m X u v) i j
  rw [sumNat_congr m _ _ hinner]
  have hpi : pairRep m i < m := pairRep_lt m i
  have hpj : pairRep m j < m := pairRep_lt m j
  by_cases hne : pairRep m i ≠ pairRep m j
  · rw [ite_eq_left hne]
    by_cases hlt : pairRep m i < pairRep m j
    · exact offdiag_sum_hit m X hSkew i j (pairRep m i) (pairRep m j) hlt hpj
        (Or.inl ⟨rfl, rfl⟩)
    · have hgt : pairRep m j < pairRep m i := by omega
      exact offdiag_sum_hit m X hSkew i j (pairRep m j) (pairRep m i) hgt hpi
        (Or.inr ⟨rfl, rfl⟩)
  · rw [ite_eq_right hne]
    have heq : pairRep m i = pairRep m j := by omega
    apply sumNat_eq_zero_of_all_zero
    intro v hv
    apply sumNat_eq_zero_of_all_zero
    intro u hu
    rw [offdiagBlock_apply_skew m X hSkew u v hu hv i j, ite_eq_right]
    rintro (⟨hi, hj⟩ | ⟨hi, hj⟩) <;> omega

/-- Антидиагональная сумма для кососимметрической `X` равна `X i j`
    при `pairRep m i = pairRep m j` и `0` при `pairRep m i ≠ pairRep m j`. -/
theorem antidiag_sum_apply_skew (m : Nat) (X : Mat (2 * m)) (hSkew : IsSkew X)
    (i j : Fin (2 * m)) :
    antidiagSum m
      (fun u => if hu : u < m then X ⟨u, by omega⟩ (comp ⟨u, by omega⟩) else 0) m i j =
      if pairRep m i = pairRep m j then X i j else 0 := by
  rw [antidiagSum_apply m _ m (Nat.le_refl m) i j]
  have hdiag : ∀ x : Fin (2 * m), X x x = 0 := by
    intro x
    have hs := hSkew x x
    omega
  have hterm : ∀ u, u < m →
      (if hu : u < m then
        (if hu' : u < m then X ⟨u, by omega⟩ (comp ⟨u, by omega⟩) else 0) *
          K ⟨u, by omega⟩ i j
       else 0) =
      if pairRep m i = u ∧ pairRep m j = u then X i j else 0 := by
    intro u hu
    rw [dite_eq_left hu, dite_eq_left hu]
    let xu : Fin (2 * m) := ⟨u, by omega⟩
    have hne : xu ≠ comp xu := (comp_ne_self (by omega : (2 * m) % 2 = 0) xu).symm
    change X xu (comp xu) * F xu (comp xu) i j = _
    rw [smul_F_apply_skew X hSkew xu (comp xu) i j hne]
    have hpi := pairRep_eq_iff m i u hu
    have hpj := pairRep_eq_iff m j u hu
    by_cases hcond : pairRep m i = u ∧ pairRep m j = u
    · rw [ite_eq_left hcond]
      rcases hpi.mp hcond.1 with hi1 | hi2 <;> rcases hpj.mp hcond.2 with hj1 | hj2
      · have hij : i = j := hi1.trans hj1.symm
        rw [← hij, hdiag i]
        split <;> rfl
      · rw [ite_eq_left (Or.inl ⟨hi1.symm, hj2.symm⟩)]
      · rw [ite_eq_left (Or.inr ⟨hi2.symm, hj1.symm⟩)]
      · have hij : i = j := hi2.trans hj2.symm
        rw [← hij, hdiag i]
        split <;> rfl
    · rw [ite_eq_right hcond, ite_eq_right]
      rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
      · exact hcond ⟨hpi.mpr (Or.inl hi.symm), hpj.mpr (Or.inr hj.symm)⟩
      · exact hcond ⟨hpi.mpr (Or.inr hi.symm), hpj.mpr (Or.inl hj.symm)⟩
  by_cases heq : pairRep m i = pairRep m j
  · rw [ite_eq_left heq]
    have hpi : pairRep m i < m := pairRep_lt m i
    rw [sumNat_congr m _ _ hterm]
    rw [sumNat_single m (pairRep m i) _ hpi]
    · rw [ite_eq_left ⟨rfl, heq.symm⟩]
    · intro u _ hne
      rw [ite_eq_right (fun h => hne h.1.symm)]
  · rw [ite_eq_right heq]
    apply sumNat_eq_zero_of_all_zero
    intro u hu
    rw [hterm u hu, ite_eq_right (fun h => heq (h.1.trans h.2.symm))]

/-- Для любой кососимметрической матрицы `X` сборка из блоков
    восстанавливает `X` поэлементно. -/
theorem reconstructFromBlocks_eq_self (m : Nat) (X : Mat (2 * m)) (hSkew : IsSkew X) :
    reconstructFromBlocks m X = X := by
  funext i j
  unfold reconstructFromBlocks matAdd
  rw [offdiag_sum_apply_skew m X hSkew i j, antidiag_sum_apply_skew m X hSkew i j]
  by_cases heq : pairRep m i = pairRep m j
  · rw [ite_eq_right (fun hne => hne heq), ite_eq_left heq, Int.zero_add]
  · rw [ite_eq_left heq, ite_eq_right heq, Int.add_zero]

/-- Из разложения `InLatticeInv m X` вытекают кососимметричность `X`,
    одинаковая чётность пар `(x, y)` и `(comp x, comp y)`,
    чётность антидиагональных элементов и делимость `tauM m X` на `4`. -/
theorem latticeInv_coords (m : Nat) (X : Mat (2 * m))
    (hInv : InLatticeInv m X) :
    IsSkew X ∧
    (∀ x y : Fin (2 * m), (X x y - X (comp x) (comp y)) % 2 = 0) ∧
    (∀ u : Fin (2 * m), X u (comp u) % 2 = 0) ∧
    tauM m X % 4 = 0 := by
  have hTau : tauM m X % 4 = 0 := tauMod4M_of_inLatticeInv m X hInv
  rcases hInv with ⟨Xp, Xm, hdecomp, hSkewP, hSkewM, hParP, hParM, hEvenM, _⟩
  refine ⟨fun i j => ?_, fun x y => ?_, fun u => ?_, hTau⟩
  · rw [hdecomp j i, hdecomp i j, hSkewP i j, hSkewM i j]
    omega
  · have hp := hParP x y
    have hm := hParM x y
    rw [hdecomp x y, hdecomp (comp x) (comp y), hp, hm]
    omega
  · have hp := hParP u (comp u)
    have hs := hSkewP u (comp u)
    rw [comp_comp u, Int.one_mul] at hp
    have hXp0 : Xp u (comp u) = 0 := by omega
    have hm := hEvenM u
    rw [hdecomp u (comp u), hXp0]
    omega

/-- Глобальная эквивалентность: при `m ≥ 2` матрица `X : Mat (2 * m)` принадлежит
    порождённой решётке Ли `InGeneratedLattice m` тогда и только тогда, когда
    она удовлетворяет координатному инварианту `InLatticeInv m`. -/
theorem inGeneratedLattice_iff_inLatticeInv (m : Nat) (hm : 2 ≤ m) (X : Mat (2 * m)) :
    InGeneratedLattice m X ↔ InLatticeInv m X := by
  refine ⟨fun hG => inGeneratedLattice_subset_inv m hG, fun hInv => ?_⟩
  rcases latticeInv_coords m X hInv with ⟨hSkew, hPair, hAntiEven, hTau4⟩
  have hOff : InGeneratedLattice m
      (sumMat m m (fun v => sumMat m v (fun u => offdiagBlock m X u v))) := by
    apply sumMat_in_generated m hm m
    intro v hvm
    apply sumMat_in_generated m hm v
    intro u huv
    exact offdiagBlock_in_generated m X u v huv hvm
      (hPair ⟨u, by omega⟩ ⟨v, by omega⟩)
      (by
        have h2 := hPair ⟨u, by omega⟩ (comp ⟨v, by omega⟩)
        rw [comp_comp] at h2
        exact h2)
  let d : Nat → Int := fun u =>
    if hu : u < m then X ⟨u, by omega⟩ (comp ⟨u, by omega⟩) else 0
  let k : Nat → Int := fun u => d u / 2
  have hd_eq : ∀ u, d u = 2 * k u := by
    intro u
    dsimp only [k, d]
    by_cases hu : u < m
    · rw [dite_eq_left hu]
      have he := hAntiEven ⟨u, by omega⟩
      omega
    · rw [dite_eq_right hu]
      omega
  have htau_eq : tauM m X = 2 * sumNat m k := by
    unfold tauM
    have hstep : ∀ r, r ≤ m →
        sumNat r (fun u => if hu : u < 2 * m then X ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) =
        2 * sumNat r k := by
      intro r hr
      induction r with
      | zero => unfold sumNat; omega
      | succ n ih =>
        have hnm : n < m := by omega
        simp only [sumNat]
        rw [ih (by omega), dite_eq_left (by omega)]
        have hcomp : (⟨2 * m - 1 - n, by omega⟩ : Fin (2 * m)) = comp ⟨n, by omega⟩ :=
          Fin.ext (by dsimp [comp])
        have hdn : X ⟨n, by omega⟩ (comp ⟨n, by omega⟩) = 2 * k n := by
          have h1 := hd_eq n
          dsimp only [d] at h1
          rw [dite_eq_left hnm] at h1
          exact h1
        rw [hcomp, hdn]
        omega
    exact hstep m (Nat.le_refl m)
  have hk_sum_even : sumNat m k % 2 = 0 := by omega
  have hAnti : InGeneratedLattice m (antidiagSum m d m) := by
    have hmat : antidiagSum m d m = antidiagSum m (fun u => 2 * k u) m :=
      congrArg (fun f => antidiagSum m f m) (funext hd_eq)
    rw [hmat]
    exact even_antidiag_sum_in_generated m hm k hk_sum_even
  rw [← reconstructFromBlocks_eq_self m X hSkew]
  exact InGeneratedLattice.add hOff hAnti

/-- Следствие: при `m ≥ 2` для любой кососимметрической матрицы `X : Mat (2 * m)`
    матрица `4 * X` принадлежит `InGeneratedLattice m`. -/
theorem four_skew_in_generated (m : Nat) (hm : 2 ≤ m) (X : Mat (2 * m))
    (hSkew : IsSkew X) :
    InGeneratedLattice m (matSmul 4 X) := by
  refine (inGeneratedLattice_iff_inLatticeInv m hm (matSmul 4 X)).mpr ?_
  let Xp : Mat (2 * m) := fun i j => 2 * (X i j + X (comp i) (comp j))
  let Xm : Mat (2 * m) := fun i j => 2 * (X i j - X (comp i) (comp j))
  have hXm_anti : ∀ u : Fin (2 * m), Xm u (comp u) = 4 * X u (comp u) := by
    intro u
    dsimp only [Xm]
    rw [comp_comp u]
    have hs := hSkew u (comp u)
    omega
  have hmod4 : ∀ M : Mat (2 * m),
      (∀ u : Fin (2 * m), M u (comp u) % 4 = 0) → TauMod4M m M := by
    intro M hM
    unfold TauMod4M tauM
    have hstep : ∀ r, r ≤ m →
        sumNat r (fun u => if hu : u < 2 * m then
          M ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) % 4 = 0 := by
      intro r hr
      induction r with
      | zero => unfold sumNat; omega
      | succ n ih =>
        simp only [sumNat]
        rw [dite_eq_left (by omega)]
        have hcomp : (⟨2 * m - 1 - n, by omega⟩ : Fin (2 * m)) = comp ⟨n, by omega⟩ :=
          Fin.ext (by dsimp [comp])
        rw [hcomp]
        have hn := hM ⟨n, by omega⟩
        have hprev := ih (by omega)
        omega
    exact hstep m (Nat.le_refl m)
  refine ⟨Xp, Xm, fun i j => ?_, fun i j => ?_, fun i j => ?_,
    fun i j => ?_, fun i j => ?_, fun u => ?_, ?_⟩
  · dsimp only [Xp, Xm, matSmul]; omega
  · dsimp only [Xp]; rw [hSkew i j, hSkew (comp i) (comp j)]; omega
  · dsimp only [Xm]; rw [hSkew i j, hSkew (comp i) (comp j)]; omega
  · dsimp only [Xp]; rw [comp_comp i, comp_comp j]; omega
  · dsimp only [Xm]; rw [comp_comp i, comp_comp j]; omega
  · rw [hXm_anti u]; omega
  · exact hmod4 Xm (fun u => by rw [hXm_anti u]; omega)

/-- Координатный синдром кососимметрической матрицы `X : Mat (2 * m)`
    относительно подрешётки `InGeneratedLattice m`. -/
structure SyndromeData (m : Nat) where
  pairDiff : Fin (2 * m) → Fin (2 * m) → Int
  antiMod2 : Fin (2 * m) → Int
  tauMod4 : Int

/-- Вычисление синдрома `SyndromeData m` для матрицы `X : Mat (2 * m)`. -/
def syndromeOf (m : Nat) (X : Mat (2 * m)) : SyndromeData m where
  pairDiff x y := (X x y - X (comp x) (comp y)) % 2
  antiMod2 u := X u (comp u) % 2
  tauMod4 := tauM m X % 4

/-- Точный двоичный логарифм индекса подрешётки `InGeneratedLattice m`
    в решётке целочисленных кососимметрических матриц размера `(2 * m) × (2 * m)`:
    `m * (m - 1)` битов на орбитах внеосевых пар, `m` битов чётности антидиагонали
    и `1` дополнительный бит из условия `tauM m X % 4 = 0` (при чётной антидиагонали). -/
def quotientIndexLog2 (m : Nat) : Nat :=
  m * (m - 1) + m + 1

/-- Тождество `quotientIndexLog2 m = m * m + 1` для всех `m ≥ 1`. -/
theorem quotientIndexLog2_eq_sq_add_one (m : Nat) (hm : 1 ≤ m) :
    quotientIndexLog2 m = m * m + 1 := by
  unfold quotientIndexLog2
  cases m with
  | zero => omega
  | succ k =>
    have hk : (k + 1) * k + (k + 1) = (k + 1) * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [Nat.add_sub_cancel, hk]

/-- Для `m = 7` (матрицы `14 × 14`, алгебра `so(14)` для `Cl(4, 0)`)
    двоичный логарифм индекса равен `7 * (7 - 1) + 7 + 1 = 50`. -/
theorem cl40_index_log2_eq_50 : quotientIndexLog2 7 = 50 := by
  decide

/-- Для кососимметрической матрицы `X : Mat (2 * m)` при `m ≥ 2` синдром `syndromeOf m X`
    зануляется тогда и только тогда, когда `X ∈ InGeneratedLattice m`. -/
theorem syndromeOf_zero_iff_inGenerated (m : Nat) (hm : 2 ≤ m) (X : Mat (2 * m))
    (hSkew : IsSkew X) :
    ((∀ x y : Fin (2 * m), (syndromeOf m X).pairDiff x y = 0) ∧
     (∀ u : Fin (2 * m), (syndromeOf m X).antiMod2 u = 0) ∧
     (syndromeOf m X).tauMod4 = 0) ↔
    InGeneratedLattice m X := by
  constructor
  · rintro ⟨hPair, hAntiEven, hTau4⟩
    have hOff : InGeneratedLattice m
        (sumMat m m (fun v => sumMat m v (fun u => offdiagBlock m X u v))) := by
      apply sumMat_in_generated m hm m
      intro v hvm
      apply sumMat_in_generated m hm v
      intro u huv
      exact offdiagBlock_in_generated m X u v huv hvm
        (hPair ⟨u, by omega⟩ ⟨v, by omega⟩)
        (by
          have h2 := hPair ⟨u, by omega⟩ (comp ⟨v, by omega⟩)
          dsimp only [syndromeOf] at h2
          rw [comp_comp] at h2
          exact h2)
    let d : Nat → Int := fun u =>
      if hu : u < m then X ⟨u, by omega⟩ (comp ⟨u, by omega⟩) else 0
    let k : Nat → Int := fun u => d u / 2
    have hd_eq : ∀ u, d u = 2 * k u := by
      intro u
      dsimp only [k, d]
      by_cases hu : u < m
      · rw [dite_eq_left hu]
        have he := hAntiEven ⟨u, by omega⟩
        dsimp only [syndromeOf] at he
        omega
      · rw [dite_eq_right hu]
        omega
    have htau_eq : tauM m X = 2 * sumNat m k := by
      unfold tauM
      have hstep : ∀ r, r ≤ m →
          sumNat r (fun u => if hu : u < 2 * m then X ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) =
          2 * sumNat r k := by
        intro r hr
        induction r with
        | zero => unfold sumNat; omega
        | succ n ih =>
          have hnm : n < m := by omega
          simp only [sumNat]
          rw [ih (by omega), dite_eq_left (by omega)]
          have hcomp : (⟨2 * m - 1 - n, by omega⟩ : Fin (2 * m)) = comp ⟨n, by omega⟩ :=
            Fin.ext (by dsimp [comp])
          have hdn : X ⟨n, by omega⟩ (comp ⟨n, by omega⟩) = 2 * k n := by
            have h1 := hd_eq n
            dsimp only [d] at h1
            rw [dite_eq_left hnm] at h1
            exact h1
          rw [hcomp, hdn]
          omega
      exact hstep m (Nat.le_refl m)
    dsimp only [syndromeOf] at hTau4
    have hk_sum_even : sumNat m k % 2 = 0 := by omega
    have hAnti : InGeneratedLattice m (antidiagSum m d m) := by
      have hmat : antidiagSum m d m = antidiagSum m (fun u => 2 * k u) m :=
        congrArg (fun f => antidiagSum m f m) (funext hd_eq)
      rw [hmat]
      exact even_antidiag_sum_in_generated m hm k hk_sum_even
    rw [← reconstructFromBlocks_eq_self m X hSkew]
    exact InGeneratedLattice.add hOff hAnti
  · intro hGen
    have hInv : InLatticeInv m X :=
      (inGeneratedLattice_iff_inLatticeInv m hm X).mp hGen
    rcases latticeInv_coords m X hInv with ⟨_, hPair, hAntiEven, hTau4⟩
    exact ⟨hPair, hAntiEven, hTau4⟩

/-- Поэлементная разность целочисленных матриц размера `n × n`. -/
def matSub {n : Nat} (X Y : Mat n) : Mat n :=
  fun i j => X i j - Y i j

/-- Разность двух кососимметрических матриц кососимметрична. -/
theorem isSkew_matSub {n : Nat} (X Y : Mat n) (hX : IsSkew X) (hY : IsSkew Y) :
    IsSkew (matSub X Y) := by
  intro i j
  dsimp only [matSub]
  have hx := hX i j
  have hy := hY i j
  omega

/-- Поэлементная линейность суммы `sumNat`. -/
private theorem sumNat_sub (r : Nat) (f g : Nat → Int) :
    sumNat r (fun u => f u - g u) = sumNat r f - sumNat r g := by
  induction r with
  | zero =>
    unfold sumNat
    omega
  | succ n ih =>
    simp only [sumNat]
    rw [ih]
    omega

/-- Аддитивность антидиагонального функционала `tauM m` относительно разности матриц. -/
theorem tauM_matSub (m : Nat) (X Y : Mat (2 * m)) :
    tauM m (matSub X Y) = tauM m X - tauM m Y := by
  unfold tauM
  have hfun :
      (fun u => if hu : u < 2 * m then
        matSub X Y ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) =
      (fun u =>
        (if hu : u < 2 * m then X ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) -
        (if hu : u < 2 * m then Y ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0)) := by
    funext u
    by_cases hu : u < 2 * m
    · simp only [hu, dite_true, matSub]
    · simp only [hu, dite_false]
      omega
  rw [hfun]
  exact sumNat_sub m _ _

/-- Критерий принадлежности одному смежному классу: для кососимметрических `X, Y : Mat (2 * m)`
    при `m ≥ 2` разность `matSub X Y` лежит в `InGeneratedLattice m` тогда и только тогда,
    когда значения `syndromeOf m X` и `syndromeOf m Y` совпадают по всем компонентам.
    Для отрицательных элементов переход опирается на евклидов остаток `Int.emod` (`%` в Lean 4),
    для которого `(a - b) % k = 0 ↔ a % k = b % k` при `k ∈ {2, 4}`.
    Примечание к `cl40_index_log2_eq_50`: значение `50 = 7 * 7 + 1` отвечает параметру
    `m = 7` (кососимметрические матрицы `14 × 14`, алгебра `so(14)`), а не спинорному
    модулю размерности `8` (`m = 4`, где `quotientIndexLog2 4 = 17`). -/
theorem coset_eq_iff_syndromeOf_eq (m : Nat) (hm : 2 ≤ m) (X Y : Mat (2 * m))
    (hX : IsSkew X) (hY : IsSkew Y) :
    InGeneratedLattice m (matSub X Y) ↔ syndromeOf m X = syndromeOf m Y := by
  rw [← syndromeOf_zero_iff_inGenerated m hm (matSub X Y) (isSkew_matSub X Y hX hY)]
  have hPairEq :
      (∀ x y : Fin (2 * m), (syndromeOf m (matSub X Y)).pairDiff x y = 0) ↔
      ((syndromeOf m X).pairDiff = (syndromeOf m Y).pairDiff) := by
    constructor
    · intro h
      funext x y
      have hxy := h x y
      dsimp only [syndromeOf, matSub] at hxy ⊢
      omega
    · intro h x y
      have hxy := congrFun (congrFun h x) y
      dsimp only [syndromeOf, matSub] at hxy ⊢
      omega
  have hAntiEq :
      (∀ u : Fin (2 * m), (syndromeOf m (matSub X Y)).antiMod2 u = 0) ↔
      ((syndromeOf m X).antiMod2 = (syndromeOf m Y).antiMod2) := by
    constructor
    · intro h
      funext u
      have hu := h u
      dsimp only [syndromeOf, matSub] at hu ⊢
      omega
    · intro h u
      have hu := congrFun h u
      dsimp only [syndromeOf, matSub] at hu ⊢
      omega
  have hTauEq :
      (syndromeOf m (matSub X Y)).tauMod4 = 0 ↔
      (syndromeOf m X).tauMod4 = (syndromeOf m Y).tauMod4 := by
    dsimp only [syndromeOf]
    rw [tauM_matSub m X Y]
    omega
  rw [hPairEq, hAntiEq, hTauEq]
  have hExt : ∀ a b : SyndromeData m,
      (a.pairDiff = b.pairDiff ∧ a.antiMod2 = b.antiMod2 ∧ a.tauMod4 = b.tauMod4) ↔
      a = b := by
    intro a b
    cases a
    cases b
    simp
  exact hExt (syndromeOf m X) (syndromeOf m Y)

/-- Независимые двоичные координаты смежного класса для `Mat (2 * m)`:
    * `pairUpper u v` (читается при `u.val < v.val`): `m * (m - 1) / 2` битов
      на орбитах `{(u, v), (comp u, comp v)}`;
    * `pairCross u v` (читается при `u.val < v.val`): `m * (m - 1) / 2` битов
      на орбитах `{(u, comp v), (comp u, v)}`;
    * `antiBit u` (`u : Fin m`): `m` битов чётности антидиагонали `X u (comp u) % 2`;
    * `tauBit`: `1` дополнительный бит, сдвигающий `tauM m X` на `2` (меняет вычет `mod 4`,
      не меняя чётность ни одной антидиагональной координаты).
    Суммарное число независимых битов равно `m * (m - 1) + m + 1 = quotientIndexLog2 m`. -/
structure BitSyndrome (m : Nat) where
  pairUpper : Fin m → Fin m → Bool
  pairCross : Fin m → Fin m → Bool
  antiBit : Fin m → Bool
  tauBit : Bool

/-- Целочисленное кодирование булева бита (`false ↦ 0`, `true ↦ 1`). -/
def boolToInt (b : Bool) : Int :=
  if b then 1 else 0

/-- Явная кососимметрическая матрица-представитель `witnessMatrix m b : Mat (2 * m)`
    для произвольного набора независимых битов `b : BitSyndrome m`.
    При `m ≥ 1` антидиагональная координата `u = 0` получает добавку `2 * boolToInt b.tauBit`,
    которая сохраняет `X 0 (comp 0) % 2` и сдвигает `tauM m X` на `2`. -/
def witnessMatrix (m : Nat) (b : BitSyndrome m) : Mat (2 * m) :=
  fun i j =>
    let iv := i.val
    let jv := j.val
    if hi : iv < m then
      if hj : jv < m then
        if iv < jv then boolToInt (b.pairUpper ⟨iv, hi⟩ ⟨jv, hj⟩)
        else if jv < iv then -boolToInt (b.pairUpper ⟨jv, hj⟩ ⟨iv, hi⟩)
        else 0
      else
        let j' := 2 * m - 1 - jv
        have hj' : j' < m := by omega
        if iv < j' then boolToInt (b.pairCross ⟨iv, hi⟩ ⟨j', hj'⟩)
        else if j' < iv then -boolToInt (b.pairCross ⟨j', hj'⟩ ⟨iv, hi⟩)
        else
          boolToInt (b.antiBit ⟨iv, hi⟩) +
            (if iv = 0 then 2 * boolToInt b.tauBit else 0)
    else
      let i' := 2 * m - 1 - iv
      have hi' : i' < m := by omega
      if hj : jv < m then
        if jv < i' then -boolToInt (b.pairCross ⟨jv, hj⟩ ⟨i', hi'⟩)
        else if i' < jv then boolToInt (b.pairCross ⟨i', hi'⟩ ⟨jv, hj⟩)
        else
          -(boolToInt (b.antiBit ⟨i', hi'⟩) +
            (if i' = 0 then 2 * boolToInt b.tauBit else 0))
      else 0

/-- Каждая матрица-представитель `witnessMatrix m b` кососимметрична. -/
theorem isSkew_witnessMatrix (m : Nat) (b : BitSyndrome m) :
    IsSkew (witnessMatrix m b) := by
  intro i j
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · simp only [witnessMatrix, hi, hj, dite_true]
    by_cases h1 : i.val < j.val
    · have h2 : ¬ j.val < i.val := by omega
      simp only [h1, h2, ite_true, ite_false]
      try omega
    · by_cases h2 : j.val < i.val
      · simp only [h1, h2, ite_true, ite_false]
        try omega
      · simp only [h1, h2, ite_false]
        rfl
  · simp only [witnessMatrix, hi, hj, dite_true, dite_false]
    by_cases h1 : i.val < 2 * m - 1 - j.val
    · have h2 : ¬ 2 * m - 1 - j.val < i.val := by omega
      simp only [h1, h2, ite_true, ite_false]
      try omega
    · by_cases h2 : 2 * m - 1 - j.val < i.val
      · simp only [h1, h2, ite_true, ite_false]
        try omega
      · have heq : 2 * m - 1 - j.val = i.val := by omega
        simp only [h1, h2, ite_false]
        simp only [heq]
        try omega
  · simp only [witnessMatrix, hi, hj, dite_true, dite_false]
    by_cases h1 : j.val < 2 * m - 1 - i.val
    · have h2 : ¬ 2 * m - 1 - i.val < j.val := by omega
      simp only [h1, h2, ite_true, ite_false]
      try omega
    · by_cases h2 : 2 * m - 1 - i.val < j.val
      · simp only [h1, h2, ite_true, ite_false]
        try omega
      · have heq : 2 * m - 1 - i.val = j.val := by omega
        simp only [h1, h2, ite_false]
        simp only [heq]
        try omega
  · simp only [witnessMatrix, hi, hj, dite_false]
    rfl

/-- Вспомогательное равенство для антидиагональных элементов матрицы `witnessMatrix m b`
    при `u : Fin m` (верхняя половина антидиагонали, по которой суммирует `tauM m`). -/
private theorem witnessMatrix_anti_eq (m : Nat) (b : BitSyndrome m) (u : Fin m) :
    witnessMatrix m b ⟨u.val, by omega⟩ ⟨2 * m - 1 - u.val, by omega⟩ =
      boolToInt (b.antiBit u) + (if u.val = 0 then 2 * boolToInt b.tauBit else 0) := by
  dsimp only [witnessMatrix]
  have hu : u.val < m := u.isLt
  have hcomp : ¬ 2 * m - 1 - u.val < m := by omega
  have hback : 2 * m - 1 - (2 * m - 1 - u.val) = u.val := by omega
  simp only [hu, hcomp, dite_true, dite_false, hback, Nat.lt_irrefl, ite_false]

/-- Восстановление всех независимых битов `pairUpper`, `pairCross`, `antiBit`
    и значения функционала `tauM` из матрицы-представителя `witnessMatrix m b`. -/
theorem witnessMatrix_recovers_bits (m : Nat) (b : BitSyndrome m) :
    (∀ u v : Fin m, u.val < v.val →
      witnessMatrix m b ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ =
        boolToInt (b.pairUpper u v) ∧
      witnessMatrix m b ⟨2 * m - 1 - u.val, by omega⟩ ⟨2 * m - 1 - v.val, by omega⟩ = 0) ∧
    (∀ u v : Fin m, u.val < v.val →
      witnessMatrix m b ⟨u.val, by omega⟩ ⟨2 * m - 1 - v.val, by omega⟩ =
        boolToInt (b.pairCross u v) ∧
      witnessMatrix m b ⟨2 * m - 1 - u.val, by omega⟩ ⟨v.val, by omega⟩ =
        boolToInt (b.pairCross u v)) ∧
    (∀ u : Fin m,
      witnessMatrix m b ⟨u.val, by omega⟩ ⟨2 * m - 1 - u.val, by omega⟩ % 2 =
        boolToInt (b.antiBit u)) ∧
    (tauM m (witnessMatrix m b) =
      sumNat m (fun k => if hk : k < m then boolToInt (b.antiBit ⟨k, hk⟩) else 0) +
        (if 0 < m then 2 * boolToInt b.tauBit else 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v huv
    constructor
    · dsimp only [witnessMatrix]
      simp only [u.isLt, v.isLt, dite_true, huv, ite_true]
    · dsimp only [witnessMatrix]
      have hu' : ¬ 2 * m - 1 - u.val < m := by omega
      have hv' : ¬ 2 * m - 1 - v.val < m := by omega
      simp only [hu', hv', dite_false]
  · intro u v huv
    constructor
    · dsimp only [witnessMatrix]
      have hv' : ¬ 2 * m - 1 - v.val < m := by omega
      have hback : 2 * m - 1 - (2 * m - 1 - v.val) = v.val := by omega
      simp only [u.isLt, hv', dite_true, dite_false, hback, huv, ite_true]
    · dsimp only [witnessMatrix]
      have hu' : ¬ 2 * m - 1 - u.val < m := by omega
      have hback : 2 * m - 1 - (2 * m - 1 - u.val) = u.val := by omega
      have hnot : ¬ v.val < u.val := by omega
      simp only [hu', v.isLt, dite_true, dite_false, hback, hnot, ite_false, huv, ite_true]
  · intro u
    rw [witnessMatrix_anti_eq m b u]
    by_cases h0 : u.val = 0 <;> cases b.antiBit u <;> cases b.tauBit <;>
      simp [h0, boolToInt] <;> omega
  · unfold tauM
    have hsplit : ∀ r : Nat, r ≤ m →
        sumNat r (fun u =>
          if hu : u < 2 * m then
            witnessMatrix m b ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩
          else 0) =
        sumNat r (fun k => if hk : k < m then boolToInt (b.antiBit ⟨k, hk⟩) else 0) +
          (if 0 < r then 2 * boolToInt b.tauBit else 0) := by
      intro r hr
      induction r with
      | zero =>
        simp only [sumNat, Nat.lt_irrefl, ite_false]
        omega
      | succ n ih =>
        have hn : n < m := by omega
        have hn2 : n < 2 * m := by omega
        simp only [sumNat, hn, hn2, dite_true]
        rw [ih (by omega), witnessMatrix_anti_eq m b ⟨n, hn⟩]
        by_cases h0 : n = 0
        · subst h0
          simp only [Nat.zero_lt_succ, Nat.lt_irrefl, ite_true, ite_false]
          omega
        · have hpos : 0 < n := by omega
          simp only [Nat.zero_lt_succ, hpos, h0, ite_true, ite_false]
          omega
    exact hsplit m (Nat.le_refl m)

/-- Вспомогательная лемма: `boolToInt` инъективен на `Bool`. -/
private theorem boolToInt_ne_of_ne {x y : Bool} (h : x ≠ y) :
    boolToInt x ≠ boolToInt y := by
  cases x <;> cases y
  · exact absurd rfl h
  · decide
  · decide
  · exact absurd rfl h

/-- Индуктивная конгруэнтность `sumNat` по поточечному равенству на `{0, ..., r - 1}`. -/
private theorem sumNat_congr_lt (r : Nat) (f g : Nat → Int)
    (h : ∀ k, k < r → f k = g k) :
    sumNat r f = sumNat r g := by
  induction r with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

/-- Различные наборы независимых битов `b₁ ≠ b₂ : BitSyndrome m` дают
    матрицы `witnessMatrix m b₁` и `witnessMatrix m b₂`, которые различаются
    хотя бы по одному из инвариантов факторпространства:
    парной разности `pairUpper`, парной сумме `pairCross`,
    чётности антидиагонали или функционалу `tauM`. -/
theorem witnessMatrix_coset_ne_of_bit_ne (m : Nat) (b₁ b₂ : BitSyndrome m)
    (hdiff :
      (∃ u v : Fin m, u.val < v.val ∧ b₁.pairUpper u v ≠ b₂.pairUpper u v) ∨
      (∃ u v : Fin m, u.val < v.val ∧ b₁.pairCross u v ≠ b₂.pairCross u v) ∨
      (∃ u : Fin m, b₁.antiBit u ≠ b₂.antiBit u) ∨
      ((∀ u : Fin m, b₁.antiBit u = b₂.antiBit u) ∧ 0 < m ∧ b₁.tauBit ≠ b₂.tauBit)) :
    (∃ u v : Fin m, u.val < v.val ∧
      witnessMatrix m b₁ ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ -
        witnessMatrix m b₁ ⟨2 * m - 1 - u.val, by omega⟩ ⟨2 * m - 1 - v.val, by omega⟩ ≠
      witnessMatrix m b₂ ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ -
        witnessMatrix m b₂ ⟨2 * m - 1 - u.val, by omega⟩ ⟨2 * m - 1 - v.val, by omega⟩) ∨
    (∃ u v : Fin m, u.val < v.val ∧
      witnessMatrix m b₁ ⟨u.val, by omega⟩ ⟨2 * m - 1 - v.val, by omega⟩ +
        witnessMatrix m b₁ ⟨2 * m - 1 - u.val, by omega⟩ ⟨v.val, by omega⟩ ≠
      witnessMatrix m b₂ ⟨u.val, by omega⟩ ⟨2 * m - 1 - v.val, by omega⟩ +
        witnessMatrix m b₂ ⟨2 * m - 1 - u.val, by omega⟩ ⟨v.val, by omega⟩) ∨
    (∃ u : Fin m,
      witnessMatrix m b₁ ⟨u.val, by omega⟩ ⟨2 * m - 1 - u.val, by omega⟩ % 2 ≠
      witnessMatrix m b₂ ⟨u.val, by omega⟩ ⟨2 * m - 1 - u.val, by omega⟩ % 2) ∨
    (tauM m (witnessMatrix m b₁) ≠ tauM m (witnessMatrix m b₂)) := by
  have r₁ := witnessMatrix_recovers_bits m b₁
  have r₂ := witnessMatrix_recovers_bits m b₂
  rcases hdiff with hU | hC | hA | ⟨hAeq, hm, hT⟩
  · rcases hU with ⟨u, v, huv, hne⟩
    left
    refine ⟨u, v, huv, ?_⟩
    rw [(r₁.1 u v huv).1, (r₁.1 u v huv).2, (r₂.1 u v huv).1, (r₂.1 u v huv).2]
    have hbt := boolToInt_ne_of_ne hne
    omega
  · rcases hC with ⟨u, v, huv, hne⟩
    right; left
    refine ⟨u, v, huv, ?_⟩
    rw [(r₁.2.1 u v huv).1, (r₁.2.1 u v huv).2, (r₂.2.1 u v huv).1, (r₂.2.1 u v huv).2]
    have hbt := boolToInt_ne_of_ne hne
    omega
  · rcases hA with ⟨u, hne⟩
    right; right; left
    refine ⟨u, ?_⟩
    rw [r₁.2.2.1 u, r₂.2.2.1 u]
    exact boolToInt_ne_of_ne hne
  · right; right; right
    rw [r₁.2.2.2, r₂.2.2.2]
    have hsum :
        sumNat m (fun k => if hk : k < m then boolToInt (b₁.antiBit ⟨k, hk⟩) else 0) =
        sumNat m (fun k => if hk : k < m then boolToInt (b₂.antiBit ⟨k, hk⟩) else 0) :=
      sumNat_congr_lt m _ _ (fun k hk => by simp only [hk, dite_true, hAeq ⟨k, hk⟩])
    rw [hsum]
    simp only [hm, ite_true]
    have hbt := boolToInt_ne_of_ne hT
    omega

/-- Каноничность синдрома: неиспользуемые значения вне области `u.val < v.val`
    (и поле `tauBit` при `m = 0`) зафиксированы значением `false`. -/
def IsCanonicalSyndrome (m : Nat) (b : BitSyndrome m) : Prop :=
  (∀ u v : Fin m, ¬ u.val < v.val → b.pairUpper u v = false) ∧
  (∀ u v : Fin m, ¬ u.val < v.val → b.pairCross u v = false) ∧
  (m = 0 → b.tauBit = false)

/-- Различие двух синдромов хотя бы на одном каноническом бите. -/
def CanonicalDiff (m : Nat) (b₁ b₂ : BitSyndrome m) : Prop :=
  (∃ u v : Fin m, u.val < v.val ∧ b₁.pairUpper u v ≠ b₂.pairUpper u v) ∨
  (∃ u v : Fin m, u.val < v.val ∧ b₁.pairCross u v ≠ b₂.pairCross u v) ∨
  (∃ u : Fin m, b₁.antiBit u ≠ b₂.antiBit u) ∨
  (0 < m ∧ b₁.tauBit ≠ b₂.tauBit)

/-- Различие образов двух матриц хотя бы по одному инварианту факторпространства. -/
def InvariantDiff (m : Nat) (X Y : Mat (2 * m)) : Prop :=
  (∃ u v : Fin m, u.val < v.val ∧
    X ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ -
      X ⟨2 * m - 1 - u.val, by omega⟩ ⟨2 * m - 1 - v.val, by omega⟩ ≠
    Y ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ -
      Y ⟨2 * m - 1 - u.val, by omega⟩ ⟨2 * m - 1 - v.val, by omega⟩) ∨
  (∃ u v : Fin m, u.val < v.val ∧
    X ⟨u.val, by omega⟩ ⟨2 * m - 1 - v.val, by omega⟩ +
      X ⟨2 * m - 1 - u.val, by omega⟩ ⟨v.val, by omega⟩ ≠
    Y ⟨u.val, by omega⟩ ⟨2 * m - 1 - v.val, by omega⟩ +
      Y ⟨2 * m - 1 - u.val, by omega⟩ ⟨v.val, by omega⟩) ∨
  (∃ u : Fin m,
    X ⟨u.val, by omega⟩ ⟨2 * m - 1 - u.val, by omega⟩ % 2 ≠
    Y ⟨u.val, by omega⟩ ⟨2 * m - 1 - u.val, by omega⟩ % 2) ∨
  (tauM m X ≠ tauM m Y)

/-- Конструктивная дихотомия для конечного семейства значений в `Bool`:
    либо все значения на `{0, ..., r - 1}` совпадают, либо найден свидетель различия. -/
private theorem fin_bool_all_eq_or_exists_ne (m r : Nat) (hr : r ≤ m)
    (f g : Fin m → Bool) :
    (∀ k (hk : k < r), f ⟨k, by omega⟩ = g ⟨k, by omega⟩) ∨
    (∃ u : Fin m, f u ≠ g u) := by
  induction r with
  | zero =>
    left
    intro k hk
    omega
  | succ n ih =>
    rcases ih (by omega) with hall | hex
    · have hn : n < m := by omega
      cases hfn : f ⟨n, hn⟩ <;> cases hgn : g ⟨n, hn⟩
      · left
        intro k hk
        if hkn : k = n then
          subst hkn
          exact hfn.trans hgn.symm
        else
          exact hall k (by omega)
      · exact Or.inr ⟨⟨n, hn⟩, by rw [hfn, hgn]; decide⟩
      · exact Or.inr ⟨⟨n, hn⟩, by rw [hfn, hgn]; decide⟩
      · left
        intro k hk
        if hkn : k = n then
          subst hkn
          exact hfn.trans hgn.symm
        else
          exact hall k (by omega)
    · exact Or.inr hex

/-- Для двух канонических синдромов отсутствие канонического различия влечёт равенство. -/
theorem eq_of_not_canonicalDiff {m : Nat} {b₁ b₂ : BitSyndrome m}
    (hc₁ : IsCanonicalSyndrome m b₁) (hc₂ : IsCanonicalSyndrome m b₂)
    (hnot : ¬ CanonicalDiff m b₁ b₂) :
    b₁ = b₂ := by
  cases b₁ with
  | mk u₁ c₁ a₁ t₁ =>
    cases b₂ with
    | mk u₂ c₂ a₂ t₂ =>
      dsimp only [IsCanonicalSyndrome, CanonicalDiff] at hc₁ hc₂ hnot
      congr 1
      · funext u v
        if huv : u.val < v.val then
          cases h1 : u₁ u v <;> cases h2 : u₂ u v
          · rfl
          · exact absurd (Or.inl ⟨u, v, huv, by rw [h1, h2]; decide⟩) hnot
          · exact absurd (Or.inl ⟨u, v, huv, by rw [h1, h2]; decide⟩) hnot
          · rfl
        else
          exact (hc₁.1 u v huv).trans (hc₂.1 u v huv).symm
      · funext u v
        if huv : u.val < v.val then
          cases h1 : c₁ u v <;> cases h2 : c₂ u v
          · rfl
          · exact absurd (Or.inr (Or.inl ⟨u, v, huv, by rw [h1, h2]; decide⟩)) hnot
          · exact absurd (Or.inr (Or.inl ⟨u, v, huv, by rw [h1, h2]; decide⟩)) hnot
          · rfl
        else
          exact (hc₁.2.1 u v huv).trans (hc₂.2.1 u v huv).symm
      · funext u
        cases h1 : a₁ u <;> cases h2 : a₂ u
        · rfl
        · exact absurd (Or.inr (Or.inr (Or.inl ⟨u, by rw [h1, h2]; decide⟩))) hnot
        · exact absurd (Or.inr (Or.inr (Or.inl ⟨u, by rw [h1, h2]; decide⟩))) hnot
        · rfl
      · if hm : 0 < m then
          cases h1 : t₁ <;> cases h2 : t₂
          · rfl
          · exact absurd (Or.inr (Or.inr (Or.inr ⟨hm, by rw [h1, h2]; decide⟩))) hnot
          · exact absurd (Or.inr (Or.inr (Or.inr ⟨hm, by rw [h1, h2]; decide⟩))) hnot
          · rfl
        else
          have hm0 : m = 0 := by omega
          exact (hc₁.2.2 hm0).trans (hc₂.2.2 hm0).symm

/-- Нормализация синдрома: обнуляет неиспользуемые значения `pairUpper` и `pairCross`
    вне области `u.val < v.val`, а также поле `tauBit` при `m = 0`. -/
def canonicalizeSyndrome (m : Nat) (b : BitSyndrome m) : BitSyndrome m where
  pairUpper u v := if u.val < v.val then b.pairUpper u v else false
  pairCross u v := if u.val < v.val then b.pairCross u v else false
  antiBit := b.antiBit
  tauBit := if 0 < m then b.tauBit else false

/-- Нормализованный синдром всегда удовлетворяет `IsCanonicalSyndrome`. -/
theorem isCanonical_canonicalizeSyndrome (m : Nat) (b : BitSyndrome m) :
    IsCanonicalSyndrome m (canonicalizeSyndrome m b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v hnot
    simp only [canonicalizeSyndrome, hnot, ite_false]
  · intro u v hnot
    simp only [canonicalizeSyndrome, hnot, ite_false]
  · intro hm0
    have hnot : ¬ 0 < m := by omega
    simp only [canonicalizeSyndrome, hnot, ite_false]

/-- На канонических синдромах нормализация действует как тождественное отображение. -/
theorem canonicalizeSyndrome_eq_self {m : Nat} {b : BitSyndrome m}
    (hc : IsCanonicalSyndrome m b) :
    canonicalizeSyndrome m b = b := by
  cases b with
  | mk u c a t =>
    dsimp only [IsCanonicalSyndrome] at hc
    dsimp only [canonicalizeSyndrome]
    have hu : (fun i j : Fin m => if i.val < j.val then u i j else false) = u := by
      funext i j
      if hij : i.val < j.val then
        rw [ite_eq_left hij]
      else
        rw [ite_eq_right hij]
        exact (hc.1 i j hij).symm
    have hcr : (fun i j : Fin m => if i.val < j.val then c i j else false) = c := by
      funext i j
      if hij : i.val < j.val then
        rw [ite_eq_left hij]
      else
        rw [ite_eq_right hij]
        exact (hc.2.1 i j hij).symm
    have ht : (if 0 < m then t else false) = t := by
      if hm : 0 < m then
        rw [ite_eq_left hm]
      else
        have hm0 : m = 0 := by omega
        rw [ite_eq_right hm]
        exact (hc.2.2 hm0).symm
    rw [hu, hcr, ht]

/-- Идемпотентность нормализации синдрома. -/
theorem canonicalizeSyndrome_idem (m : Nat) (b : BitSyndrome m) :
    canonicalizeSyndrome m (canonicalizeSyndrome m b) = canonicalizeSyndrome m b :=
  canonicalizeSyndrome_eq_self (isCanonical_canonicalizeSyndrome m b)

/-- Нормализация сохраняет канонические различия между синдромами. -/
theorem canonicalDiff_of_canonicalize_diff {m : Nat} {b₁ b₂ : BitSyndrome m}
    (hcan : CanonicalDiff m (canonicalizeSyndrome m b₁) (canonicalizeSyndrome m b₂)) :
    CanonicalDiff m b₁ b₂ := by
  rcases hcan with ⟨u, v, huv, hne⟩ | ⟨u, v, huv, hne⟩ | ⟨u, hne⟩ | ⟨hm, hne⟩
  · refine Or.inl ⟨u, v, huv, ?_⟩
    dsimp only [canonicalizeSyndrome] at hne
    rw [ite_eq_left huv, ite_eq_left huv] at hne
    exact hne
  · refine Or.inr (Or.inl ⟨u, v, huv, ?_⟩)
    dsimp only [canonicalizeSyndrome] at hne
    rw [ite_eq_left huv, ite_eq_left huv] at hne
    exact hne
  · exact Or.inr (Or.inr (Or.inl ⟨u, hne⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨hm, ?_⟩))
    dsimp only [canonicalizeSyndrome] at hne
    rw [ite_eq_left hm, ite_eq_left hm] at hne
    exact hne

/-- Нормализация не меняет матрицу-представитель `witnessMatrix m b`. -/
theorem witnessMatrix_canonicalize (m : Nat) (b : BitSyndrome m) :
    witnessMatrix m (canonicalizeSyndrome m b) = witnessMatrix m b := by
  funext i j
  dsimp only [witnessMatrix, canonicalizeSyndrome]
  if hi : i.val < m then
    if hj : j.val < m then
      simp only [hi, hj, dite_true]
      if h1 : i.val < j.val then
        simp only [h1, ite_true]
      else if h2 : j.val < i.val then
        simp only [h1, h2, ite_true, ite_false]
      else
        simp only [h1, h2, ite_false]
    else
      simp only [hi, hj, dite_true, dite_false]
      if h1 : i.val < 2 * m - 1 - j.val then
        simp only [h1, ite_true]
      else if h2 : 2 * m - 1 - j.val < i.val then
        simp only [h1, h2, ite_true, ite_false]
      else
        have hpos : 0 < m := by omega
        simp only [h1, h2, ite_false]
        rw [ite_eq_left hpos]
  else
    if hj : j.val < m then
      simp only [hi, hj, dite_true, dite_false]
      if h1 : j.val < 2 * m - 1 - i.val then
        simp only [h1, ite_true]
      else if h2 : 2 * m - 1 - i.val < j.val then
        simp only [h1, h2, ite_true, ite_false]
      else
        have hpos : 0 < m := by omega
        simp only [h1, h2, ite_false]
        rw [ite_eq_left hpos]
    else
      simp only [hi, hj, dite_false]

/-- Конструктивный поиск пары `(u, v)` с `u.val < v.val < r` и `f u v ≠ g u v`
    при фиксированном `v.val = n`. -/
private theorem fin_pair_row_eq_or_exists_ne (m n r : Nat) (hn : n < m) (hr : r ≤ n)
    (f g : Fin m → Fin m → Bool) :
    (∀ i (hi : i < r), f ⟨i, by omega⟩ ⟨n, hn⟩ = g ⟨i, by omega⟩ ⟨n, hn⟩) ∨
    (∃ u v : Fin m, u.val < v.val ∧ f u v ≠ g u v) := by
  induction r with
  | zero =>
    left
    intro i hi
    omega
  | succ k ih =>
    rcases ih (by omega) with hall | hex
    · have hk : k < m := by omega
      have hkn : k < n := Nat.lt_of_succ_le hr
      cases h1 : f ⟨k, hk⟩ ⟨n, hn⟩ <;> cases h2 : g ⟨k, hk⟩ ⟨n, hn⟩
      · left
        intro i hi
        if hik : i = k then
          have hfin : (⟨i, by omega⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext hik
          rw [hfin]
          exact h1.trans h2.symm
        else
          exact hall i (by omega)
      · exact Or.inr ⟨⟨k, hk⟩, ⟨n, hn⟩, hkn, by rw [h1, h2]; decide⟩
      · exact Or.inr ⟨⟨k, hk⟩, ⟨n, hn⟩, hkn, by rw [h1, h2]; decide⟩
      · left
        intro i hi
        if hik : i = k then
          have hfin : (⟨i, by omega⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext hik
          rw [hfin]
          exact h1.trans h2.symm
        else
          exact hall i (by omega)
    · exact Or.inr hex

/-- Конструктивная дихотомия для строго верхнего треугольника `u.val < v.val < r`. -/
private theorem fin_pair_bool_all_eq_or_exists_ne (m r : Nat) (hr : r ≤ m)
    (f g : Fin m → Fin m → Bool) :
    (∀ i j (hi : i < r) (hj : j < r), i < j →
      f ⟨i, by omega⟩ ⟨j, by omega⟩ = g ⟨i, by omega⟩ ⟨j, by omega⟩) ∨
    (∃ u v : Fin m, u.val < v.val ∧ f u v ≠ g u v) := by
  induction r with
  | zero =>
    left
    intro i j hi hj hij
    omega
  | succ n ih =>
    rcases ih (by omega) with hall | hex
    · have hn : n < m := by omega
      rcases fin_pair_row_eq_or_exists_ne m n n hn (Nat.le_refl n) f g with hrow | hhex
      · left
        intro i j hi hj hij
        if hjn : j = n then
          subst hjn
          exact hrow i hij
        else
          exact hall i j (by omega) (by omega) hij
      · exact Or.inr hhex
    · exact Or.inr hex

/-- Переход от `CanonicalDiff` к `InvariantDiff` на матрицах-представителях
    через `witnessMatrix_coset_ne_of_bit_ne`. -/
theorem witnessMatrix_invariants_ne_of_canonical_ne (m : Nat) (b₁ b₂ : BitSyndrome m)
    (hcan : CanonicalDiff m b₁ b₂) :
    InvariantDiff m (witnessMatrix m b₁) (witnessMatrix m b₂) := by
  apply witnessMatrix_coset_ne_of_bit_ne m b₁ b₂
  rcases hcan with hU | hC | hA | ⟨hm, hT⟩
  · exact Or.inl hU
  · exact Or.inr (Or.inl hC)
  · exact Or.inr (Or.inr (Or.inl hA))
  · rcases fin_bool_all_eq_or_exists_ne m m (Nat.le_refl m) b₁.antiBit b₂.antiBit with
      hAeq | hAne
    · exact Or.inr (Or.inr (Or.inr ⟨fun u => hAeq u.val u.isLt, hm, hT⟩))
    · exact Or.inr (Or.inr (Or.inl hAne))

/-- Конструктивная разрешимость предиката `CanonicalDiff m b₁ b₂` без `Classical.choice`. -/
theorem canonicalDiff_or_not (m : Nat) (b₁ b₂ : BitSyndrome m) :
    CanonicalDiff m b₁ b₂ ∨ ¬ CanonicalDiff m b₁ b₂ := by
  rcases fin_pair_bool_all_eq_or_exists_ne m m (Nat.le_refl m) b₁.pairUpper b₂.pairUpper with
    hUeq | hUne
  · rcases fin_pair_bool_all_eq_or_exists_ne m m (Nat.le_refl m) b₁.pairCross b₂.pairCross with
      hCeq | hCne
    · rcases fin_bool_all_eq_or_exists_ne m m (Nat.le_refl m) b₁.antiBit b₂.antiBit with
        hAeq | hAne
      · have hnot_of_tau : (0 < m → b₁.tauBit = b₂.tauBit) → ¬ CanonicalDiff m b₁ b₂ := by
          intro htau hdiff
          rcases hdiff with ⟨u, v, huv, hne⟩ | ⟨u, v, huv, hne⟩ | ⟨u, hne⟩ | ⟨hm', hne⟩
          · exact hne (hUeq u.val v.val u.isLt v.isLt huv)
          · exact hne (hCeq u.val v.val u.isLt v.isLt huv)
          · exact hne (hAeq u.val u.isLt)
          · exact hne (htau hm')
        if hm : 0 < m then
          cases h1 : b₁.tauBit <;> cases h2 : b₂.tauBit
          · exact Or.inr (hnot_of_tau (fun _ => h1.trans h2.symm))
          · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hm, by rw [h1, h2]; decide⟩)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hm, by rw [h1, h2]; decide⟩)))
          · exact Or.inr (hnot_of_tau (fun _ => h1.trans h2.symm))
        else
          exact Or.inr (hnot_of_tau (fun hm' => False.elim (hm hm')))
      · exact Or.inl (Or.inr (Or.inr (Or.inl hAne)))
    · exact Or.inl (Or.inr (Or.inl hCne))
  · exact Or.inl (Or.inl hUne)

/-- Если нормализованные синдромы не совпадают, то исходные синдромы
    различаются хотя бы на одном каноническом бите (конструктивно). -/
theorem canonicalDiff_of_canonicalize_ne {m : Nat} {b₁ b₂ : BitSyndrome m}
    (hne : canonicalizeSyndrome m b₁ ≠ canonicalizeSyndrome m b₂) :
    CanonicalDiff m b₁ b₂ := by
  rcases canonicalDiff_or_not m (canonicalizeSyndrome m b₁) (canonicalizeSyndrome m b₂) with
    hcan | hnot
  · exact canonicalDiff_of_canonicalize_diff hcan
  · exact absurd
      (eq_of_not_canonicalDiff
        (isCanonical_canonicalizeSyndrome m b₁)
        (isCanonical_canonicalizeSyndrome m b₂)
        hnot)
      hne

/-- Итоговое разделение смежных классов: различные нормализованные синдромы
    дают матрицы `witnessMatrix m b₁` и `witnessMatrix m b₂`, различимые
    по инвариантам факторпространства. -/
theorem witnessMatrix_invariants_ne_of_canonicalize_ne {m : Nat} {b₁ b₂ : BitSyndrome m}
    (hne : canonicalizeSyndrome m b₁ ≠ canonicalizeSyndrome m b₂) :
    InvariantDiff m (witnessMatrix m b₁) (witnessMatrix m b₂) :=
  witnessMatrix_invariants_ne_of_canonical_ne m b₁ b₂
    (canonicalDiff_of_canonicalize_ne hne)

/-- Конструктивная контрапозиция: отсутствие различий по инвариантам
    факторпространства влечёт совпадение нормализованных синдромов. -/
theorem canonicalizeSyndrome_eq_of_not_invariantDiff {m : Nat} {b₁ b₂ : BitSyndrome m}
    (hnot : ¬ InvariantDiff m (witnessMatrix m b₁) (witnessMatrix m b₂)) :
    canonicalizeSyndrome m b₁ = canonicalizeSyndrome m b₂ := by
  rcases canonicalDiff_or_not m (canonicalizeSyndrome m b₁) (canonicalizeSyndrome m b₂) with
    hcan | hnocan
  · exact absurd
      (witnessMatrix_invariants_ne_of_canonical_ne m b₁ b₂
        (canonicalDiff_of_canonicalize_diff hcan))
      hnot
  · exact eq_of_not_canonicalDiff
      (isCanonical_canonicalizeSyndrome m b₁)
      (isCanonical_canonicalizeSyndrome m b₂)
      hnocan

/-- Инъективность `witnessMatrix` с точностью до нормализации синдрома. -/
theorem canonicalizeSyndrome_eq_of_witnessMatrix_eq {m : Nat} {b₁ b₂ : BitSyndrome m}
    (heq : witnessMatrix m b₁ = witnessMatrix m b₂) :
    canonicalizeSyndrome m b₁ = canonicalizeSyndrome m b₂ := by
  apply canonicalizeSyndrome_eq_of_not_invariantDiff
  intro hdiff
  rcases hdiff with ⟨u, v, _, hne⟩ | ⟨u, v, _, hne⟩ | ⟨u, hne⟩ | hne
  · rw [heq] at hne
    exact hne rfl
  · rw [heq] at hne
    exact hne rfl
  · rw [heq] at hne
    exact hne rfl
  · rw [heq] at hne
    exact hne rfl

/-- Отражение `InvariantDiff` по второму аргументу (симметрия различия). -/
theorem invariantDiff_symm {m : Nat} {X Y : Mat (2 * m)}
    (h : InvariantDiff m X Y) : InvariantDiff m Y X := by
  rcases h with ⟨u, v, huv, hne⟩ | ⟨u, v, huv, hne⟩ | ⟨u, hne⟩ | hne
  · exact Or.inl ⟨u, v, huv, fun heq => hne heq.symm⟩
  · exact Or.inr (Or.inl ⟨u, v, huv, fun heq => hne heq.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u, fun heq => hne heq.symm⟩))
  · exact Or.inr (Or.inr (Or.inr fun heq => hne heq.symm))

/-- Иррефлексивность `InvariantDiff`. -/
theorem invariantDiff_irrefl (m : Nat) (X : Mat (2 * m)) :
    ¬ InvariantDiff m X X := by
  intro h
  rcases h with ⟨_, _, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne⟩ | hne
  · exact hne rfl
  · exact hne rfl
  · exact hne rfl
  · exact hne rfl

/-- Равенство `witnessMatrix` на паре синдромов равносильно совпадению
    их нормализованных форм `canonicalizeSyndrome`. -/
theorem witnessMatrix_eq_iff_canonicalize_eq (m : Nat) (b₁ b₂ : BitSyndrome m) :
    witnessMatrix m b₁ = witnessMatrix m b₂ ↔
    canonicalizeSyndrome m b₁ = canonicalizeSyndrome m b₂ := by
  constructor
  · exact canonicalizeSyndrome_eq_of_witnessMatrix_eq
  · intro heq
    rw [← witnessMatrix_canonicalize m b₁, ← witnessMatrix_canonicalize m b₂, heq]

/-- Различие нормализованных синдромов равносильно различию образов
    `witnessMatrix` по инвариантам факторпространства `InvariantDiff`. -/
theorem canonicalize_ne_iff_invariantDiff (m : Nat) (b₁ b₂ : BitSyndrome m) :
    canonicalizeSyndrome m b₁ ≠ canonicalizeSyndrome m b₂ ↔
    InvariantDiff m (witnessMatrix m b₁) (witnessMatrix m b₂) := by
  constructor
  · exact witnessMatrix_invariants_ne_of_canonicalize_ne
  · intro hdiff heq
    have hw : witnessMatrix m b₁ = witnessMatrix m b₂ :=
      (witnessMatrix_eq_iff_canonicalize_eq m b₁ b₂).mpr heq
    rw [hw] at hdiff
    exact invariantDiff_irrefl m (witnessMatrix m b₂) hdiff

/-- Проверка нечётности целого числа по евклидову остатку `Int.emod`. -/
def isOddInt (z : Int) : Bool := z % 2 == 1

theorem boolToInt_isOddInt (z : Int) : boolToInt (isOddInt z) = z % 2 := by
  have hge : 0 ≤ z % 2 := Int.emod_nonneg z (by decide)
  have hlt : z % 2 < 2 := Int.emod_lt_of_pos z (by decide)
  unfold isOddInt boolToInt
  rcases (by omega : z % 2 = 0 ∨ z % 2 = 1) with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

/-- Сумма вычетов чётности верхней половины антидиагонали. -/
def antiParitySum (m : Nat) (X : Mat (2 * m)) : Int :=
  sumNat m (fun k =>
    if hk : k < m then
      X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2
    else 0)

/-- Разность `tauM m X - antiParitySum m X` всегда чётна, поэтому её остаток
    по модулю `4` равен `0` или `2`. -/
theorem tauM_sub_antiParitySum_mod4 (m : Nat) (X : Mat (2 * m)) :
    (tauM m X - antiParitySum m X) % 4 = 0 ∨
    (tauM m X - antiParitySum m X) % 4 = 2 := by
  let d : Int := tauM m X - antiParitySum m X
  have hge : 0 ≤ d % 4 := Int.emod_nonneg d (by decide)
  have hlt : d % 4 < 4 := Int.emod_lt_of_pos d (by decide)
  have heven : d % 2 = 0 := by
    dsimp only [d]
    unfold tauM antiParitySum
    have hstep : ∀ r, r ≤ m →
        (sumNat r (fun u =>
          if hu : u < 2 * m then X ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) -
         sumNat r (fun k =>
          if hk : k < m then
            X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2
          else 0)) % 2 = 0 := by
      intro r hr
      induction r with
      | zero => simp only [sumNat]; omega
      | succ n ih =>
        have hn : n < m := by omega
        have hn2 : n < 2 * m := by omega
        simp only [sumNat, hn, hn2, dite_true]
        have hprev := ih (by omega)
        omega
    exact hstep m (Nat.le_refl m)
  have hmod : (d % 4) % 2 = 0 := by
    have h := Int.emod_emod_of_dvd d (by decide : (2 : Int) ∣ 4)
    rw [heven] at h
    exact h
  have hcases : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact Or.inl h0
  · rw [h1] at hmod; cases hmod
  · exact Or.inr h2
  · rw [h3] at hmod; cases hmod

/-- Извлечение канонического набора независимых битов из матрицы `X`.
    Знак в `pairCross` согласован с `syndromeOf.pairDiff`; интерпретация как
    координаты смежного класса по `InGeneratedLattice m` действует при `2 ≤ m`. -/
def decodeBitSyndrome (m : Nat) (X : Mat (2 * m)) : BitSyndrome m where
  pairUpper u v :=
    if u.val < v.val then
      let xu : Fin (2 * m) := ⟨u.val, by omega⟩
      let xv : Fin (2 * m) := ⟨v.val, by omega⟩
      isOddInt (X xu xv - X (comp xu) (comp xv))
    else false
  pairCross u v :=
    if u.val < v.val then
      let xu : Fin (2 * m) := ⟨u.val, by omega⟩
      let xv : Fin (2 * m) := ⟨v.val, by omega⟩
      isOddInt (X xu (comp xv) - X (comp xu) xv)
    else false
  antiBit u :=
    isOddInt (X ⟨u.val, by omega⟩ ⟨2 * m - 1 - u.val, by omega⟩)
  tauBit :=
    if 0 < m then (tauM m X - antiParitySum m X) % 4 == 2 else false

theorem sum_antiBit_decode_eq_antiParitySum (m : Nat) (X : Mat (2 * m)) :
    sumNat m (fun k =>
      if hk : k < m then boolToInt ((decodeBitSyndrome m X).antiBit ⟨k, hk⟩) else 0) =
    antiParitySum m X := by
  unfold antiParitySum
  have hstep : ∀ r, r ≤ m →
      sumNat r (fun k =>
        if hk : k < m then boolToInt ((decodeBitSyndrome m X).antiBit ⟨k, hk⟩) else 0) =
      sumNat r (fun k =>
        if hk : k < m then
          X ⟨k, by omega⟩ ⟨2 * m - 1 - k, by omega⟩ % 2
        else 0) := by
    intro r hr
    induction r with
    | zero => rfl
    | succ n ih =>
      have hn : n < m := by omega
      simp only [sumNat, hn, dite_true]
      rw [ih (by omega)]
      exact congrArg (fun t : Int => _ + t) (boolToInt_isOddInt _)
  exact hstep m (Nat.le_refl m)

theorem decodeBitSyndrome_isCanonical (m : Nat) (X : Mat (2 * m)) :
    IsCanonicalSyndrome m (decodeBitSyndrome m X) :=
  ⟨fun _ _ h => by dsimp only [decodeBitSyndrome]; exact ite_eq_right h,
   fun _ _ h => by dsimp only [decodeBitSyndrome]; exact ite_eq_right h,
   fun hm => by dsimp only [decodeBitSyndrome]; exact ite_eq_right (by omega)⟩

/-- Восстановление `tauM m X % 4` из `antiParitySum m X` и бита `tauBit`
    декодированного синдрома `decodeBitSyndrome m X`. -/
theorem tauMod4_decode_eq (m : Nat) (X : Mat (2 * m)) :
    (sumNat m (fun k =>
        if hk : k < m then boolToInt ((decodeBitSyndrome m X).antiBit ⟨k, hk⟩) else 0) +
      (if 0 < m then 2 * boolToInt (decodeBitSyndrome m X).tauBit else 0)) % 4 =
    (syndromeOf m X).tauMod4 := by
  rw [sum_antiBit_decode_eq_antiParitySum m X]
  by_cases hm : 0 < m
  · have htauBit :
        (decodeBitSyndrome m X).tauBit =
          ((tauM m X - antiParitySum m X) % 4 == 2) := by
      dsimp only [decodeBitSyndrome]
      exact ite_eq_left hm
    rw [ite_eq_left hm, htauBit]
    change (antiParitySum m X +
        2 * boolToInt ((tauM m X - antiParitySum m X) % 4 == 2)) % 4 =
      tauM m X % 4
    have ha : Int := antiParitySum m X
    have ht : Int := tauM m X
    rcases tauM_sub_antiParitySum_mod4 m X with h0 | h2
    · have hbeq : ((tauM m X - antiParitySum m X) % 4 == 2) = false := by
        rw [h0]; decide
      rw [hbeq]
      change (antiParitySum m X + 2 * 0) % 4 = tauM m X % 4
      have hlin : ∀ a t : Int, (t - a) % 4 = 0 → (a + 2 * 0) % 4 = t % 4 := by
        intro a t h
        omega
      exact hlin (antiParitySum m X) (tauM m X) h0
    · have hbeq : ((tauM m X - antiParitySum m X) % 4 == 2) = true := by
        rw [h2]; decide
      rw [hbeq]
      change (antiParitySum m X + 2 * 1) % 4 = tauM m X % 4
      have hlin : ∀ a t : Int, (t - a) % 4 = 2 → (a + 2 * 1) % 4 = t % 4 := by
        intro a t h
        omega
      exact hlin (antiParitySum m X) (tauM m X) h2
  · have hm0 : m = 0 := by omega
    subst hm0
    rfl

/-- Согласованность `decodeBitSyndrome m X` с координатами `syndromeOf m X`
    на орбитах `pairUpper`, `pairCross` (при `u.val < v.val`) и на антидиагонали. -/
theorem decodeBitSyndrome_matches_syndromeOf (m : Nat) (X : Mat (2 * m)) :
    (∀ u v : Fin m, u.val < v.val →
      boolToInt ((decodeBitSyndrome m X).pairUpper u v) =
        (syndromeOf m X).pairDiff ⟨u.val, by omega⟩ ⟨v.val, by omega⟩) ∧
    (∀ u v : Fin m, u.val < v.val →
      boolToInt ((decodeBitSyndrome m X).pairCross u v) =
        (syndromeOf m X).pairDiff ⟨u.val, by omega⟩ (comp ⟨v.val, by omega⟩)) ∧
    (∀ u : Fin m,
      boolToInt ((decodeBitSyndrome m X).antiBit u) =
        (syndromeOf m X).antiMod2 ⟨u.val, by omega⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    dsimp only [decodeBitSyndrome, syndromeOf]
    rw [ite_eq_left huv]
    exact boolToInt_isOddInt _
  · intro u v huv
    dsimp only [decodeBitSyndrome, syndromeOf]
    rw [ite_eq_left huv, comp_comp]
    exact boolToInt_isOddInt _
  · intro u
    dsimp only [decodeBitSyndrome, syndromeOf]
    have hc : comp (⟨u.val, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 1 - u.val, by omega⟩ :=
      Fin.ext (by dsimp [comp])
    rw [hc]
    exact boolToInt_isOddInt _

/-- Для кососимметрических матриц `X, Y : Mat (2 * m)` при `2 ≤ m` равенство
    декодированных битовых синдромов равносильно принадлежности разности
    `matSub X Y` порождённой решётке `InGeneratedLattice m`. -/
theorem decodeBitSyndrome_eq_iff_coset (m : Nat) (hm : 2 ≤ m)
    (X Y : Mat (2 * m)) (hX : IsSkew X) (hY : IsSkew Y) :
    decodeBitSyndrome m X = decodeBitSyndrome m Y ↔
    InGeneratedLattice m (matSub X Y) := by
  have hboolInj : ∀ a b : Bool, boolToInt a = boolToInt b → a = b := by
    intro a b hab
    cases a <;> cases b <;> first | rfl | cases hab
  have hmatchX := decodeBitSyndrome_matches_syndromeOf m X
  have hmatchY := decodeBitSyndrome_matches_syndromeOf m Y
  constructor
  · intro hdec
    have hD : IsSkew (matSub X Y) := isSkew_matSub X Y hX hY
    have hOff : InGeneratedLattice m
        (sumMat m m (fun v => sumMat m v (fun u => offdiagBlock m (matSub X Y) u v))) := by
      apply sumMat_in_generated m hm m
      intro v hvm
      apply sumMat_in_generated m hm v
      intro u huv
      have hum : u < m := by omega
      let fu : Fin m := ⟨u, hum⟩
      let fv : Fin m := ⟨v, hvm⟩
      have hU : (syndromeOf m X).pairDiff ⟨u, by omega⟩ ⟨v, by omega⟩ =
          (syndromeOf m Y).pairDiff ⟨u, by omega⟩ ⟨v, by omega⟩ := by
        rw [← hmatchX.1 fu fv huv, ← hmatchY.1 fu fv huv, hdec]
      have hC : (syndromeOf m X).pairDiff ⟨u, by omega⟩ (comp ⟨v, by omega⟩) =
          (syndromeOf m Y).pairDiff ⟨u, by omega⟩ (comp ⟨v, by omega⟩) := by
        rw [← hmatchX.2.1 fu fv huv, ← hmatchY.2.1 fu fv huv, hdec]
      dsimp only [syndromeOf] at hU hC
      rw [comp_comp] at hC
      exact offdiagBlock_in_generated m (matSub X Y) u v huv hvm
        (by dsimp only [matSub]; omega)
        (by dsimp only [matSub]; omega)
    let d : Nat → Int := fun u =>
      if hu : u < m then matSub X Y ⟨u, by omega⟩ (comp ⟨u, by omega⟩) else 0
    let k : Nat → Int := fun u => d u / 2
    have hAntiEven : ∀ u : Fin m,
        matSub X Y ⟨u.val, by omega⟩ (comp ⟨u.val, by omega⟩) % 2 = 0 := by
      intro u
      have hA : (syndromeOf m X).antiMod2 ⟨u.val, by omega⟩ =
          (syndromeOf m Y).antiMod2 ⟨u.val, by omega⟩ := by
        rw [← hmatchX.2.2 u, ← hmatchY.2.2 u, hdec]
      dsimp only [syndromeOf] at hA
      dsimp only [matSub]
      omega
    have hhalf : ∀ z : Int, z % 2 = 0 → z = 2 * (z / 2) := by
      intro z hz
      omega
    have hd_eq : ∀ u, d u = 2 * k u := by
      intro u
      dsimp only [k, d]
      by_cases hu : u < m
      · rw [dite_eq_left hu]
        exact hhalf _ (hAntiEven ⟨u, hu⟩)
      · rw [dite_eq_right hu]
        rfl
    have htau_eq : tauM m (matSub X Y) = 2 * sumNat m k := by
      unfold tauM
      have hstep : ∀ r, r ≤ m →
          sumNat r (fun u =>
            if hu : u < 2 * m then matSub X Y ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩ else 0) =
          2 * sumNat r k := by
        intro r hr
        induction r with
        | zero => unfold sumNat; omega
        | succ n ih =>
          have hnm : n < m := by omega
          have hn2 : n < 2 * m := by omega
          simp only [sumNat, hn2, dite_true]
          rw [ih (by omega)]
          have hcomp : (⟨2 * m - 1 - n, by omega⟩ : Fin (2 * m)) = comp ⟨n, by omega⟩ :=
            Fin.ext (by dsimp [comp])
          have hdn : matSub X Y ⟨n, by omega⟩ (comp ⟨n, by omega⟩) = 2 * k n := by
            have h1 := hd_eq n
            dsimp only [d] at h1
            rw [dite_eq_left hnm] at h1
            exact h1
          rw [hcomp, hdn]
          omega
      exact hstep m (Nat.le_refl m)
    have hTauEq : (syndromeOf m X).tauMod4 = (syndromeOf m Y).tauMod4 := by
      rw [← tauMod4_decode_eq m X, ← tauMod4_decode_eq m Y, hdec]
    have hTau4 : tauM m (matSub X Y) % 4 = 0 := by
      rw [tauM_matSub m X Y]
      dsimp only [syndromeOf] at hTauEq
      omega
    have hk_sum_even : sumNat m k % 2 = 0 := by omega
    have hAnti : InGeneratedLattice m (antidiagSum m d m) := by
      have hmat : antidiagSum m d m = antidiagSum m (fun u => 2 * k u) m :=
        congrArg (fun f => antidiagSum m f m) (funext hd_eq)
      rw [hmat]
      exact even_antidiag_sum_in_generated m hm k hk_sum_even
    rw [← reconstructFromBlocks_eq_self m (matSub X Y) hD]
    exact InGeneratedLattice.add hOff hAnti
  · intro hGen
    have hsyn : syndromeOf m X = syndromeOf m Y :=
      (coset_eq_iff_syndromeOf_eq m hm X Y hX hY).mp hGen
    have hpair : ∀ x y : Fin (2 * m),
        (syndromeOf m X).pairDiff x y = (syndromeOf m Y).pairDiff x y :=
      fun x y => congrFun (congrFun (congrArg SyndromeData.pairDiff hsyn) x) y
    have hanti : ∀ u : Fin (2 * m),
        (syndromeOf m X).antiMod2 u = (syndromeOf m Y).antiMod2 u :=
      fun u => congrFun (congrArg SyndromeData.antiMod2 hsyn) u
    have htau : (syndromeOf m X).tauMod4 = (syndromeOf m Y).tauMod4 :=
      congrArg SyndromeData.tauMod4 hsyn
    apply eq_of_not_canonicalDiff
      (decodeBitSyndrome_isCanonical m X)
      (decodeBitSyndrome_isCanonical m Y)
    intro hdiff
    rcases hdiff with ⟨u, v, huv, hne⟩ | ⟨u, v, huv, hne⟩ | ⟨u, hne⟩ | ⟨_, hne⟩
    · apply hne
      apply hboolInj
      rw [hmatchX.1 u v huv, hmatchY.1 u v huv]
      exact hpair ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
    · apply hne
      apply hboolInj
      rw [hmatchX.2.1 u v huv, hmatchY.2.1 u v huv]
      exact hpair ⟨u.val, by omega⟩ (comp ⟨v.val, by omega⟩)
    · apply hne
      apply hboolInj
      rw [hmatchX.2.2 u, hmatchY.2.2 u]
      exact hanti ⟨u.val, by omega⟩
    · apply hne
      have hanti_eq : ∀ k : Fin m,
          (decodeBitSyndrome m X).antiBit k = (decodeBitSyndrome m Y).antiBit k := by
        intro k
        apply hboolInj
        rw [hmatchX.2.2 k, hmatchY.2.2 k]
        exact hanti ⟨k.val, by omega⟩
      have hap : antiParitySum m X = antiParitySum m Y := by
        rw [← sum_antiBit_decode_eq_antiParitySum m X,
            ← sum_antiBit_decode_eq_antiParitySum m Y]
        exact sumNat_congr_lt m _ _ (fun k hk => by
          rw [dite_eq_left hk, dite_eq_left hk, hanti_eq ⟨k, hk⟩])
      dsimp only [syndromeOf] at htau
      dsimp only [decodeBitSyndrome]
      have hpos : 0 < m := by omega
      rw [ite_eq_left hpos, ite_eq_left hpos, hap]
      have hmod : (tauM m X - antiParitySum m Y) % 4 =
          (tauM m Y - antiParitySum m Y) % 4 := by
        omega
      rw [hmod]

/-- Кососимметрическая матрица-представитель `repMatrix m b : Mat (2 * m)`,
    согласованная по знаку с `decodeBitSyndrome m` на всех орбитах
    (`pairUpper`, `pairCross`, `antiBit`, `tauBit`): на орбите `pairCross`
    ненулевым оставлен только верхне-правый блок `(u, comp v)` при `u < v`
    (и кососимметричный к нему `(comp v, u)`), благодаря чему разность
    `X u (comp v) - X (comp u) v` равна `boolToInt (b.pairCross u v)`. -/
def repMatrix (m : Nat) (b : BitSyndrome m) : Mat (2 * m) :=
  fun i j =>
    let iv := i.val
    let jv := j.val
    if hi : iv < m then
      if hj : jv < m then
        if iv < jv then boolToInt (b.pairUpper ⟨iv, hi⟩ ⟨jv, hj⟩)
        else if jv < iv then -boolToInt (b.pairUpper ⟨jv, hj⟩ ⟨iv, hi⟩)
        else 0
      else
        let j' := 2 * m - 1 - jv
        have hj' : j' < m := by omega
        if iv < j' then boolToInt (b.pairCross ⟨iv, hi⟩ ⟨j', hj'⟩)
        else if j' < iv then 0
        else
          boolToInt (b.antiBit ⟨iv, hi⟩) +
            (if iv = 0 then 2 * boolToInt b.tauBit else 0)
    else
      let i' := 2 * m - 1 - iv
      have hi' : i' < m := by omega
      if hj : jv < m then
        if jv < i' then -boolToInt (b.pairCross ⟨jv, hj⟩ ⟨i', hi'⟩)
        else if i' < jv then 0
        else
          -(boolToInt (b.antiBit ⟨i', hi'⟩) +
            (if i' = 0 then 2 * boolToInt b.tauBit else 0))
      else 0

/-- Каждая матрица-представитель `repMatrix m b` кососимметрична. -/
theorem isSkew_repMatrix (m : Nat) (b : BitSyndrome m) :
    IsSkew (repMatrix m b) := by
  intro i j
  by_cases hi : i.val < m <;> by_cases hj : j.val < m
  · simp only [repMatrix, hi, hj, dite_true]
    by_cases h1 : i.val < j.val
    · have h2 : ¬ j.val < i.val := by omega
      simp only [h1, h2, ite_true, ite_false]
      try omega
    · by_cases h2 : j.val < i.val
      · simp only [h1, h2, ite_true, ite_false]
        try omega
      · simp only [h1, h2, ite_false]
        rfl
  · simp only [repMatrix, hi, hj, dite_true, dite_false]
    by_cases h1 : i.val < 2 * m - 1 - j.val
    · have h2 : ¬ 2 * m - 1 - j.val < i.val := by omega
      simp only [h1, h2, ite_true, ite_false]
      try omega
    · by_cases h2 : 2 * m - 1 - j.val < i.val
      · simp only [h1, h2, ite_true, ite_false]
        rfl
      · have heq : 2 * m - 1 - j.val = i.val := by omega
        simp only [h1, h2, ite_false]
        simp only [heq]
        try omega
  · simp only [repMatrix, hi, hj, dite_true, dite_false]
    by_cases h1 : j.val < 2 * m - 1 - i.val
    · have h2 : ¬ 2 * m - 1 - i.val < j.val := by omega
      simp only [h1, h2, ite_true, ite_false]
      try omega
    · by_cases h2 : 2 * m - 1 - i.val < j.val
      · simp only [h1, h2, ite_true, ite_false]
        rfl
      · have heq : 2 * m - 1 - i.val = j.val := by omega
        simp only [h1, h2, ite_false]
        simp only [heq]
        try omega
  · simp only [repMatrix, hi, hj, dite_false]
    rfl

/-- Антидиагональные элементы матрицы `repMatrix m b` на верхней половине `u : Fin m`. -/
private theorem repMatrix_anti_eq (m : Nat) (b : BitSyndrome m) (u : Fin m) :
    repMatrix m b ⟨u.val, by omega⟩ ⟨2 * m - 1 - u.val, by omega⟩ =
      boolToInt (b.antiBit u) + (if u.val = 0 then 2 * boolToInt b.tauBit else 0) := by
  dsimp only [repMatrix]
  have hu : u.val < m := u.isLt
  have hcomp : ¬ 2 * m - 1 - u.val < m := by omega
  have hback : 2 * m - 1 - (2 * m - 1 - u.val) = u.val := by omega
  simp only [hu, hcomp, dite_true, dite_false, hback, Nat.lt_irrefl, ite_false]

/-- Правая обратная: декодер `decodeBitSyndrome m` восстанавливает из
    `repMatrix m b` нормализованный синдром `canonicalizeSyndrome m b`. -/
theorem decodeBitSyndrome_repMatrix (m : Nat) (b : BitSyndrome m) :
    decodeBitSyndrome m (repMatrix m b) = canonicalizeSyndrome m b := by
  have hboolInj : ∀ x y : Bool, boolToInt x = boolToInt y → x = y := by
    intro x y hxy
    cases x <;> cases y <;> first | rfl | cases hxy
  have hanti : ∀ u : Fin m,
      (decodeBitSyndrome m (repMatrix m b)).antiBit u = b.antiBit u := by
    intro u
    apply hboolInj
    dsimp only [decodeBitSyndrome]
    rw [boolToInt_isOddInt, repMatrix_anti_eq m b u]
    by_cases h0 : u.val = 0 <;> cases b.antiBit u <;> cases b.tauBit <;>
      simp [h0, boolToInt] <;> omega
  have hap : antiParitySum m (repMatrix m b) =
      sumNat m (fun k => if hk : k < m then boolToInt (b.antiBit ⟨k, hk⟩) else 0) := by
    rw [← sum_antiBit_decode_eq_antiParitySum m (repMatrix m b)]
    exact sumNat_congr_lt m _ _ (fun k hk => by
      rw [dite_eq_left hk, dite_eq_left hk, hanti ⟨k, hk⟩])
  have htau : tauM m (repMatrix m b) =
      antiParitySum m (repMatrix m b) +
        (if 0 < m then 2 * boolToInt b.tauBit else 0) := by
    rw [hap]
    unfold tauM
    have hsplit : ∀ r : Nat, r ≤ m →
        sumNat r (fun u =>
          if hu : u < 2 * m then
            repMatrix m b ⟨u, hu⟩ ⟨2 * m - 1 - u, by omega⟩
          else 0) =
        sumNat r (fun k => if hk : k < m then boolToInt (b.antiBit ⟨k, hk⟩) else 0) +
          (if 0 < r then 2 * boolToInt b.tauBit else 0) := by
      intro r hr
      induction r with
      | zero =>
        simp only [sumNat, Nat.lt_irrefl, ite_false]
        omega
      | succ n ih =>
        have hn : n < m := by omega
        have hn2 : n < 2 * m := by omega
        simp only [sumNat, hn, hn2, dite_true]
        rw [ih (by omega), repMatrix_anti_eq m b ⟨n, hn⟩]
        by_cases h0 : n = 0
        · subst h0
          simp only [Nat.zero_lt_succ, Nat.lt_irrefl, ite_true, ite_false]
          omega
        · have hpos : 0 < n := by omega
          simp only [Nat.zero_lt_succ, hpos, h0, ite_true, ite_false]
          omega
    exact hsplit m (Nat.le_refl m)
  apply eq_of_not_canonicalDiff
    (decodeBitSyndrome_isCanonical m (repMatrix m b))
    (isCanonical_canonicalizeSyndrome m b)
  intro hdiff
  rcases hdiff with ⟨u, v, huv, hne⟩ | ⟨u, v, huv, hne⟩ | ⟨u, hne⟩ | ⟨hm, hne⟩
  · apply hne
    apply hboolInj
    dsimp only [decodeBitSyndrome, canonicalizeSyndrome]
    rw [ite_eq_left huv, ite_eq_left huv, boolToInt_isOddInt]
    have h1 : repMatrix m b ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ =
        boolToInt (b.pairUpper u v) := by
      dsimp only [repMatrix]
      simp only [u.isLt, v.isLt, dite_true, huv, ite_true]
    have h2 : repMatrix m b (comp ⟨u.val, by omega⟩) (comp ⟨v.val, by omega⟩) = 0 := by
      dsimp only [repMatrix, comp]
      have hu' : ¬ 2 * m - 1 - u.val < m := by omega
      have hv' : ¬ 2 * m - 1 - v.val < m := by omega
      simp only [hu', hv', dite_false]
    rw [h1, h2]
    cases b.pairUpper u v <;> decide
  · apply hne
    apply hboolInj
    dsimp only [decodeBitSyndrome, canonicalizeSyndrome]
    rw [ite_eq_left huv, ite_eq_left huv, boolToInt_isOddInt]
    have h1 : repMatrix m b ⟨u.val, by omega⟩ (comp ⟨v.val, by omega⟩) =
        boolToInt (b.pairCross u v) := by
      dsimp only [repMatrix, comp]
      have hv' : ¬ 2 * m - 1 - v.val < m := by omega
      have hback : 2 * m - 1 - (2 * m - 1 - v.val) = v.val := by omega
      simp only [u.isLt, hv', dite_true, dite_false, hback, huv, ite_true]
    have h2 : repMatrix m b (comp ⟨u.val, by omega⟩) ⟨v.val, by omega⟩ = 0 := by
      dsimp only [repMatrix, comp]
      have hu' : ¬ 2 * m - 1 - u.val < m := by omega
      have hback : 2 * m - 1 - (2 * m - 1 - u.val) = u.val := by omega
      have hnot : ¬ v.val < u.val := by omega
      simp only [hu', v.isLt, dite_true, dite_false, hback, hnot, ite_false, huv, ite_true]
    rw [h1, h2]
    cases b.pairCross u v <;> decide
  · exact hne (hanti u)
  · apply hne
    dsimp only [decodeBitSyndrome, canonicalizeSyndrome]
    rw [ite_eq_left hm, ite_eq_left hm, htau, ite_eq_left hm]
    cases b.tauBit <;> simp [boolToInt] <;> omega
/-- Существование канонического представителя: всякая кососимметрическая матрица
    `X : Mat (2 * m)` при `2 ≤ m` отличается от
    `repMatrix m (decodeBitSyndrome m X)` на элемент порождённой решётки
    `InGeneratedLattice m`. -/
theorem matSub_repMatrix_decode_in_generated (m : Nat) (hm : 2 ≤ m)
    (X : Mat (2 * m)) (hX : IsSkew X) :
    InGeneratedLattice m (matSub X (repMatrix m (decodeBitSyndrome m X))) := by
  apply (decodeBitSyndrome_eq_iff_coset m hm X
    (repMatrix m (decodeBitSyndrome m X)) hX
    (isSkew_repMatrix m (decodeBitSyndrome m X))).mp
  rw [decodeBitSyndrome_repMatrix m (decodeBitSyndrome m X)]
  exact (canonicalizeSyndrome_eq_self (decodeBitSyndrome_isCanonical m X)).symm

/-- Единственность канонического представителя: если разность двух матриц
    `repMatrix m b₁` и `repMatrix m b₂` для канонических синдромов `b₁, b₂`
    принадлежит `InGeneratedLattice m` при `2 ≤ m`, то `b₁ = b₂`. -/
theorem repMatrix_coset_unique (m : Nat) (hm : 2 ≤ m)
    {b₁ b₂ : BitSyndrome m}
    (hb₁ : canonicalizeSyndrome m b₁ = b₁)
    (hb₂ : canonicalizeSyndrome m b₂ = b₂)
    (hGen : InGeneratedLattice m (matSub (repMatrix m b₁) (repMatrix m b₂))) :
    b₁ = b₂ := by
  have hdec : decodeBitSyndrome m (repMatrix m b₁) =
      decodeBitSyndrome m (repMatrix m b₂) :=
    (decodeBitSyndrome_eq_iff_coset m hm
      (repMatrix m b₁) (repMatrix m b₂)
      (isSkew_repMatrix m b₁) (isSkew_repMatrix m b₂)).mpr hGen
  rw [decodeBitSyndrome_repMatrix m b₁, decodeBitSyndrome_repMatrix m b₂,
      hb₁, hb₂] at hdec
  exact hdec

section AuditModule1

/-- Явное совпадение локального `matSub` с базовым `EvenClifford01a.matSub`. -/
theorem matSub_eq_base {n : Nat} (X Y : Mat n) :
    EvenClifford05ExactQuotient.matSub X Y = EvenClifford01a.matSub X Y :=
  rfl

/-- Замкнутость `InGeneratedLattice m` относительно локального `matSub`. -/
theorem matSub_local_in_generated (m : Nat) {A B : Mat (2 * m)}
    (hA : InGeneratedLattice m A) (hB : InGeneratedLattice m B) :
    InGeneratedLattice m (EvenClifford05ExactQuotient.matSub A B) := by
  rw [matSub_eq_base]
  exact matSub_in_generated m hA hB

/-- Двусторонняя эквивалентность предиката `IsCanonicalSyndrome` и неподвижной точки
    нормализатора `canonicalizeSyndrome`. -/
theorem isCanonicalSyndrome_iff_canonicalize_eq_self (m : Nat) (b : BitSyndrome m) :
    IsCanonicalSyndrome m b ↔ canonicalizeSyndrome m b = b := by
  constructor
  · exact canonicalizeSyndrome_eq_self
  · intro heq
    rw [← heq]
    exact isCanonical_canonicalizeSyndrome m b

section AuditModule2

/-- Чётность произведения двух соседних натуральных чисел `m * (m - 1)`. -/
theorem two_mul_tri_eq_mul_pred (m : Nat) :
    2 * (m * (m - 1) / 2) = m * (m - 1) := by
  cases m with
  | zero => rfl
  | succ k =>
    rw [Nat.add_sub_cancel]
    induction k with
    | zero => rfl
    | succ r ih =>
      have h1 : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by
        calc
          (r + 1 + 1) * (r + 1) = (r + 1) * (r + 1 + 1) := Nat.mul_comm _ _
          _ = (r + 1) * r + (r + 1) * 2 := Nat.mul_add (r + 1) r 2
          _ = (r + 1) * r + 2 * (r + 1) := by rw [Nat.mul_comm (r + 1) 2]
      rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.mul_add, ih]

/-- Сумма числа слотов `pairUpper`, `pairCross`, `antiBit` и `tauBit`
    равна `quotientIndexLog2 m`. -/
theorem bitSyndrome_slot_count_eq_quotientIndexLog2 (m : Nat) :
    m * (m - 1) / 2 + m * (m - 1) / 2 + m + 1 = quotientIndexLog2 m := by
  unfold quotientIndexLog2
  have h := two_mul_tri_eq_mul_pred m
  omega

/-- Для `m = 7` (`so(14)`) разложение `21 + 21 + 7 + 1 = 50 = quotientIndexLog2 7`. -/
theorem cl40_slot_decomp :
    7 * (7 - 1) / 2 + 7 * (7 - 1) / 2 + 7 + 1 = 50 := by
  decide

section AuditModule3

/-- Для произвольных (не обязательно канонических) синдромов `b₁, b₂ : BitSyndrome m`
    при `2 ≤ m` принадлежность разности `repMatrix m b₁ - repMatrix m b₂`
    порождённой решётке `InGeneratedLattice m` равносильна совпадению их
    нормализованных форм `canonicalizeSyndrome m b₁ = canonicalizeSyndrome m b₂`. -/
theorem repMatrix_coset_iff_canonicalize_eq (m : Nat) (hm : 2 ≤ m)
    (b₁ b₂ : BitSyndrome m) :
    InGeneratedLattice m
      (EvenClifford05ExactQuotient.matSub (repMatrix m b₁) (repMatrix m b₂)) ↔
    canonicalizeSyndrome m b₁ = canonicalizeSyndrome m b₂ := by
  rw [← decodeBitSyndrome_eq_iff_coset m hm
        (repMatrix m b₁) (repMatrix m b₂)
        (isSkew_repMatrix m b₁) (isSkew_repMatrix m b₂),
      decodeBitSyndrome_repMatrix m b₁,
      decodeBitSyndrome_repMatrix m b₂]

/-- Равенство смежных классов `repMatrix m b₁` и `repMatrix m b₂`
    на канонических синдромах при `2 ≤ m` равносильно равенству `b₁ = b₂`. -/
theorem repMatrix_coset_iff_eq_of_isCanonical (m : Nat) (hm : 2 ≤ m)
    {b₁ b₂ : BitSyndrome m}
    (hc₁ : IsCanonicalSyndrome m b₁)
    (hc₂ : IsCanonicalSyndrome m b₂) :
    InGeneratedLattice m
      (EvenClifford05ExactQuotient.matSub (repMatrix m b₁) (repMatrix m b₂)) ↔
    b₁ = b₂ := by
  constructor
  · exact repMatrix_coset_unique m hm
      (canonicalizeSyndrome_eq_self hc₁)
      (canonicalizeSyndrome_eq_self hc₂)
  · intro heq
    subst heq
    have hz :
        EvenClifford05ExactQuotient.matSub (repMatrix m b₁) (repMatrix m b₁) =
          (fun _ _ => 0) := by
      funext i j
      exact Int.sub_self (repMatrix m b₁ i j)
    rw [hz]
    exact matZero_in_generated m hm

section AuditModule4

/-- Упаковка значений `f i j` для фиксированного столбца `j < m`
    и строк `i = 0, ..., k - 1` (при `k ≤ j`). -/
def packTriCol (m : Nat) (f : Fin m → Fin m → Bool)
    (j : Nat) (hj : j < m) : (k : Nat) → k ≤ j → List Bool
  | 0, _ => []
  | k + 1, hk =>
    packTriCol m f j hj k (Nat.le_of_succ_le hk) ++
      [f ⟨k, Nat.lt_trans hk hj⟩ ⟨j, hj⟩]

/-- Упаковка строго верхнего треугольника `0 ≤ i < j < r` (при `r ≤ m`). -/
def packTri (m : Nat) (f : Fin m → Fin m → Bool) :
    (r : Nat) → r ≤ m → List Bool
  | 0, _ => []
  | r + 1, hr =>
    packTri m f r (Nat.le_of_succ_le hr) ++
      packTriCol m f r (Nat.lt_of_succ_le hr) r (Nat.le_refl r)

/-- Упаковка первых `r` координат вектора `g : Fin m → Bool` (при `r ≤ m`). -/
def packVec (m : Nat) (g : Fin m → Bool) :
    (r : Nat) → r ≤ m → List Bool
  | 0, _ => []
  | r + 1, hr =>
    packVec m g r (Nat.le_of_succ_le hr) ++ [g ⟨r, Nat.lt_of_succ_le hr⟩]

/-- Длина столбца `packTriCol m f j hj k hk` равна `k`. -/
theorem length_packTriCol (m : Nat) (f : Fin m → Fin m → Bool)
    (j : Nat) (hj : j < m) :
    ∀ (k : Nat) (hk : k ≤ j), (packTriCol m f j hj k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [packTriCol, List.length_append, List.length_singleton,
      length_packTriCol m f j hj k (Nat.le_of_succ_le hk)]

/-- Длина треугольника `packTri m f r hr` равна `r * (r - 1) / 2`. -/
theorem length_packTri (m : Nat) (f : Fin m → Fin m → Bool) :
    ∀ (r : Nat) (hr : r ≤ m), (packTri m f r hr).length = r * (r - 1) / 2
  | 0, _ => rfl
  | r + 1, hr => by
    simp only [packTri, List.length_append,
      length_packTri m f r (Nat.le_of_succ_le hr),
      length_packTriCol m f r (Nat.lt_of_succ_le hr) r (Nat.le_refl r),
      Nat.add_sub_cancel]
    have h0 := two_mul_tri_eq_mul_pred r
    have h1 := two_mul_tri_eq_mul_pred (r + 1)
    rw [Nat.add_sub_cancel] at h1
    have hstep : (r + 1) * r = r * (r - 1) + 2 * r := by
      cases r with
      | zero => rfl
      | succ s =>
        rw [Nat.add_sub_cancel]
        calc
          (s + 1 + 1) * (s + 1) = (s + 1) * (s + 1 + 1) := Nat.mul_comm _ _
          _ = (s + 1) * s + (s + 1) * 2 := Nat.mul_add (s + 1) s 2
          _ = (s + 1) * s + 2 * (s + 1) := by rw [Nat.mul_comm (s + 1) 2]
    omega

/-- Длина вектора `packVec m g r hr` равна `r`. -/
theorem length_packVec (m : Nat) (g : Fin m → Bool) :
    ∀ (r : Nat) (hr : r ≤ m), (packVec m g r hr).length = r
  | 0, _ => rfl
  | r + 1, hr => by
    simp only [packVec, List.length_append, List.length_singleton,
      length_packVec m g r (Nat.le_of_succ_le hr)]

/-- Плоская битовая запись синдрома `b : BitSyndrome m`. -/
def packBitSyndrome (m : Nat) (b : BitSyndrome m) : List Bool :=
  packTri m b.pairUpper m (Nat.le_refl m) ++
    packTri m b.pairCross m (Nat.le_refl m) ++
    packVec m b.antiBit m (Nat.le_refl m) ++
    [b.tauBit]

/-- Точная длина плоской битовой записи синдрома равна `quotientIndexLog2 m`.
    Примечание: формальное равенство длин действует при всех `m : Nat`,
    однако независимым битом `tauBit` является лишь при `1 ≤ m`
    (при `m = 0` предикат `IsCanonicalSyndrome` фиксирует `tauBit = false`),
    а решёточная интерпретация смежных классов действует при `2 ≤ m`. -/
theorem length_packBitSyndrome (m : Nat) (b : BitSyndrome m) :
    (packBitSyndrome m b).length = quotientIndexLog2 m := by
  simp only [packBitSyndrome, List.length_append, List.length_singleton,
    length_packTri m b.pairUpper m (Nat.le_refl m),
    length_packTri m b.pairCross m (Nat.le_refl m),
    length_packVec m b.antiBit m (Nat.le_refl m)]
  exact bitSyndrome_slot_count_eq_quotientIndexLog2 m

section AuditModule5

/-- Если `a₁ ++ b₁ = a₂ ++ b₂` и `a₁.length = a₂.length`, то `a₁ = a₂ ∧ b₁ = b₂`. -/
theorem append_eq_of_length_eq {α : Type _} {a₁ b₁ a₂ b₂ : List α}
    (hlen : a₁.length = a₂.length) (h : a₁ ++ b₁ = a₂ ++ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => exact ⟨rfl, h⟩
    | cons _ _ => cases hlen
  | cons x xs ih =>
    cases a₂ with
    | nil => cases hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hxs, hb⟩ := ih hlen h.2
      exact ⟨by rw [h.1, hxs], hb⟩

/-- Совпадение `packVec m g₁ r hr = packVec m g₂ r hr` равносильно совпадению
    `g₁` и `g₂` на всех индексах `i < r`. -/
theorem packVec_eq_iff (m : Nat) (g₁ g₂ : Fin m → Bool) :
    ∀ (r : Nat) (hr : r ≤ m),
      packVec m g₁ r hr = packVec m g₂ r hr ↔
        ∀ (i : Nat) (hi : i < r),
          g₁ ⟨i, Nat.lt_of_lt_of_le hi hr⟩ = g₂ ⟨i, Nat.lt_of_lt_of_le hi hr⟩
  | 0, _ => by
    constructor
    · intro _ i hi; cases hi
    · intro _; rfl
  | r + 1, hr => by
    constructor
    · intro heq i hi
      have hlen :
          (packVec m g₁ r (Nat.le_of_succ_le hr)).length =
            (packVec m g₂ r (Nat.le_of_succ_le hr)).length := by
        rw [length_packVec, length_packVec]
      obtain ⟨hpre, hlast⟩ := append_eq_of_length_eq hlen heq
      simp only [List.cons.injEq, and_true] at hlast
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inl hieq =>
        simpa [hieq] using hlast
      | inr hir =>
        exact (packVec_eq_iff m g₁ g₂ r (Nat.le_of_succ_le hr)).mp hpre i hir
    · intro hpt
      simp only [packVec]
      have hpre :
          packVec m g₁ r (Nat.le_of_succ_le hr) =
            packVec m g₂ r (Nat.le_of_succ_le hr) :=
        (packVec_eq_iff m g₁ g₂ r (Nat.le_of_succ_le hr)).mpr
          (fun i hi => hpt i (Nat.lt_succ_of_lt hi))
      have hlast :
          g₁ ⟨r, Nat.lt_of_succ_le hr⟩ = g₂ ⟨r, Nat.lt_of_succ_le hr⟩ :=
        hpt r (Nat.lt_succ_self r)
      rw [hpre, hlast]

/-- Совпадение `packTriCol m f₁ j hj k hk = packTriCol m f₂ j hj k hk`
    равносильно совпадению `f₁ ⟨i, _⟩ ⟨j, hj⟩ = f₂ ⟨i, _⟩ ⟨j, hj⟩` при `i < k`. -/
theorem packTriCol_eq_iff (m : Nat) (f₁ f₂ : Fin m → Fin m → Bool)
    (j : Nat) (hj : j < m) :
    ∀ (k : Nat) (hk : k ≤ j),
      packTriCol m f₁ j hj k hk = packTriCol m f₂ j hj k hk ↔
        ∀ (i : Nat) (hi : i < k),
          f₁ ⟨i, Nat.lt_trans (Nat.lt_of_lt_of_le hi hk) hj⟩ ⟨j, hj⟩ =
            f₂ ⟨i, Nat.lt_trans (Nat.lt_of_lt_of_le hi hk) hj⟩ ⟨j, hj⟩
  | 0, _ => by
    constructor
    · intro _ i hi; cases hi
    · intro _; rfl
  | k + 1, hk => by
    constructor
    · intro heq i hi
      have hlen :
          (packTriCol m f₁ j hj k (Nat.le_of_succ_le hk)).length =
            (packTriCol m f₂ j hj k (Nat.le_of_succ_le hk)).length := by
        rw [length_packTriCol, length_packTriCol]
      obtain ⟨hpre, hlast⟩ := append_eq_of_length_eq hlen heq
      simp only [List.cons.injEq, and_true] at hlast
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inl hieq =>
        simpa [hieq] using hlast
      | inr hik =>
        exact (packTriCol_eq_iff m f₁ f₂ j hj k (Nat.le_of_succ_le hk)).mp hpre i hik
    · intro hpt
      simp only [packTriCol]
      have hpre :
          packTriCol m f₁ j hj k (Nat.le_of_succ_le hk) =
            packTriCol m f₂ j hj k (Nat.le_of_succ_le hk) :=
        (packTriCol_eq_iff m f₁ f₂ j hj k (Nat.le_of_succ_le hk)).mpr
          (fun i hi => hpt i (Nat.lt_succ_of_lt hi))
      have hlast :
          f₁ ⟨k, Nat.lt_trans hk hj⟩ ⟨j, hj⟩ = f₂ ⟨k, Nat.lt_trans hk hj⟩ ⟨j, hj⟩ :=
        hpt k (Nat.lt_succ_self k)
      rw [hpre, hlast]

/-- Совпадение `packTri m f₁ r hr = packTri m f₂ r hr` равносильно совпадению
    `f₁` и `f₂` на всех строго верхнетреугольных парах `i < j < r`. -/
theorem packTri_eq_iff (m : Nat) (f₁ f₂ : Fin m → Fin m → Bool) :
    ∀ (r : Nat) (hr : r ≤ m),
      packTri m f₁ r hr = packTri m f₂ r hr ↔
        ∀ (i j : Nat) (hij : i < j) (hjr : j < r),
          f₁ ⟨i, Nat.lt_of_lt_of_le (Nat.lt_trans hij hjr) hr⟩
             ⟨j, Nat.lt_of_lt_of_le hjr hr⟩ =
          f₂ ⟨i, Nat.lt_of_lt_of_le (Nat.lt_trans hij hjr) hr⟩
             ⟨j, Nat.lt_of_lt_of_le hjr hr⟩
  | 0, _ => by
    constructor
    · intro _ _ _ _ hjr; cases hjr
    · intro _; rfl
  | r + 1, hr => by
    constructor
    · intro heq i j hij hjr
      have hlen :
          (packTri m f₁ r (Nat.le_of_succ_le hr)).length =
            (packTri m f₂ r (Nat.le_of_succ_le hr)).length := by
        rw [length_packTri, length_packTri]
      obtain ⟨hpre, hcol⟩ := append_eq_of_length_eq hlen heq
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hjr) with
      | inl hjeq =>
        have hir : i < r := by simpa [hjeq] using hij
        have hval :=
          (packTriCol_eq_iff m f₁ f₂ r (Nat.lt_of_succ_le hr) r (Nat.le_refl r)).mp
            hcol i hir
        simpa [hjeq] using hval
      | inr hjr' =>
        exact (packTri_eq_iff m f₁ f₂ r (Nat.le_of_succ_le hr)).mp hpre i j hij hjr'
    · intro hpt
      simp only [packTri]
      have hpre :
          packTri m f₁ r (Nat.le_of_succ_le hr) =
            packTri m f₂ r (Nat.le_of_succ_le hr) :=
        (packTri_eq_iff m f₁ f₂ r (Nat.le_of_succ_le hr)).mpr
          (fun i j hij hjr => hpt i j hij (Nat.lt_succ_of_lt hjr))
      have hcol :
          packTriCol m f₁ r (Nat.lt_of_succ_le hr) r (Nat.le_refl r) =
            packTriCol m f₂ r (Nat.lt_of_succ_le hr) r (Nat.le_refl r) :=
        (packTriCol_eq_iff m f₁ f₂ r (Nat.lt_of_succ_le hr) r (Nat.le_refl r)).mpr
          (fun i hi => hpt i r hi (Nat.lt_succ_self r))
      rw [hpre, hcol]

/-- Следствие для полного вектора `g₁, g₂ : Fin m → Bool`. -/
theorem packVec_full_eq_iff (m : Nat) (g₁ g₂ : Fin m → Bool) :
    packVec m g₁ m (Nat.le_refl m) = packVec m g₂ m (Nat.le_refl m) ↔
      ∀ i : Fin m, g₁ i = g₂ i := by
  rw [packVec_eq_iff m g₁ g₂ m (Nat.le_refl m)]
  constructor
  · intro h i
    exact h i.val i.isLt
  · intro h i hi
    exact h ⟨i, hi⟩

/-- Следствие для полного строго верхнего треугольника `i.val < j.val`. -/
theorem packTri_full_eq_iff (m : Nat) (f₁ f₂ : Fin m → Fin m → Bool) :
    packTri m f₁ m (Nat.le_refl m) = packTri m f₂ m (Nat.le_refl m) ↔
      ∀ i j : Fin m, i.val < j.val → f₁ i j = f₂ i j := by
  rw [packTri_eq_iff m f₁ f₂ m (Nat.le_refl m)]
  constructor
  · intro h i j hij
    exact h i.val j.val hij j.isLt
  · intro h i j hij hjr
    exact h ⟨i, Nat.lt_trans hij hjr⟩ ⟨j, hjr⟩ hij

section AuditModule6

/-- Внутренняя идемпотентность `canonicalizeSyndrome m`: не зависит от
    внешних имён лемм в файле и работает как для пропозиционального, так и
    для булева ветвления в полях `BitSyndrome m`. -/
private theorem canonicalizeSyndrome_idem_local (m : Nat) (b : BitSyndrome m) :
    canonicalizeSyndrome m (canonicalizeSyndrome m b) =
      canonicalizeSyndrome m b := by
  cases b
  simp only [canonicalizeSyndrome]
  congr 1
  · funext i j
    split <;> simp_all
  · funext i j
    split <;> simp_all
  · split <;> simp_all

/-- Равенство плоских битовых записей `packBitSyndrome m b₁ = packBitSyndrome m b₂`
    равносильно покомпонентному совпадению всех независимых битовых слотов:
    `pairUpper` и `pairCross` при `i.val < j.val`, `antiBit` при всех `i : Fin m`
    и `tauBit`. -/
theorem packBitSyndrome_eq_iff (m : Nat) (b₁ b₂ : BitSyndrome m) :
    packBitSyndrome m b₁ = packBitSyndrome m b₂ ↔
      (∀ i j : Fin m, i.val < j.val → b₁.pairUpper i j = b₂.pairUpper i j) ∧
      (∀ i j : Fin m, i.val < j.val → b₁.pairCross i j = b₂.pairCross i j) ∧
      (∀ i : Fin m, b₁.antiBit i = b₂.antiBit i) ∧
      b₁.tauBit = b₂.tauBit := by
  unfold packBitSyndrome
  constructor
  · intro h
    have hlen123 :
        (packTri m b₁.pairUpper m (Nat.le_refl m) ++
          packTri m b₁.pairCross m (Nat.le_refl m) ++
          packVec m b₁.antiBit m (Nat.le_refl m)).length =
        (packTri m b₂.pairUpper m (Nat.le_refl m) ++
          packTri m b₂.pairCross m (Nat.le_refl m) ++
          packVec m b₂.antiBit m (Nat.le_refl m)).length := by
      simp only [List.length_append, length_packTri, length_packVec]
    obtain ⟨h123, htauList⟩ := append_eq_of_length_eq hlen123 h
    simp only [List.cons.injEq, and_true] at htauList
    have hlen12 :
        (packTri m b₁.pairUpper m (Nat.le_refl m) ++
          packTri m b₁.pairCross m (Nat.le_refl m)).length =
        (packTri m b₂.pairUpper m (Nat.le_refl m) ++
          packTri m b₂.pairCross m (Nat.le_refl m)).length := by
      simp only [List.length_append, length_packTri]
    obtain ⟨h12, hantiList⟩ := append_eq_of_length_eq hlen12 h123
    have hlen1 :
        (packTri m b₁.pairUpper m (Nat.le_refl m)).length =
        (packTri m b₂.pairUpper m (Nat.le_refl m)).length := by
      rw [length_packTri, length_packTri]
    obtain ⟨hupList, hcrList⟩ := append_eq_of_length_eq hlen1 h12
    exact ⟨(packTri_full_eq_iff m b₁.pairUpper b₂.pairUpper).mp hupList,
      (packTri_full_eq_iff m b₁.pairCross b₂.pairCross).mp hcrList,
      (packVec_full_eq_iff m b₁.antiBit b₂.antiBit).mp hantiList,
      htauList⟩
  · rintro ⟨hup, hcr, hanti, htau⟩
    rw [(packTri_full_eq_iff m b₁.pairUpper b₂.pairUpper).mpr hup,
      (packTri_full_eq_iff m b₁.pairCross b₂.pairCross).mpr hcr,
      (packVec_full_eq_iff m b₁.antiBit b₂.antiBit).mpr hanti,
      htau]

/-- На неподвижных точках `canonicalizeSyndrome m` плоская битовая упаковка
    `packBitSyndrome m` инъективна: равенство битовых строк длины
    `quotientIndexLog2 m` равносильно равенству структур `b₁ = b₂`. -/
theorem packBitSyndrome_eq_iff_of_fixed (m : Nat)
    {b₁ b₂ : BitSyndrome m}
    (hcan₁ : canonicalizeSyndrome m b₁ = b₁)
    (hcan₂ : canonicalizeSyndrome m b₂ = b₂) :
    packBitSyndrome m b₁ = packBitSyndrome m b₂ ↔ b₁ = b₂ := by
  constructor
  · intro hpack
    obtain ⟨hup, hcr, hanti, htau⟩ := (packBitSyndrome_eq_iff m b₁ b₂).mp hpack
    rw [← hcan₁, ← hcan₂]
    cases b₁
    cases b₂
    simp only [canonicalizeSyndrome]
    congr 1
    · funext i j
      split <;> first | rfl | exact hup i j (by assumption) | exact hup i j (of_decide_eq_true (by assumption))
    · funext i j
      split <;> first | rfl | exact hcr i j (by assumption) | exact hcr i j (of_decide_eq_true (by assumption))
    · funext i
      exact hanti i
    · split <;> first | rfl | exact htau
  · intro heq
    rw [heq]

/-- Вариант инъективности `packBitSyndrome m` для предикативной формы
    `IsCanonicalSyndrome m`. -/
theorem packBitSyndrome_eq_iff_of_isCanonical (m : Nat)
    {b₁ b₂ : BitSyndrome m}
    (hc₁ : IsCanonicalSyndrome m b₁)
    (hc₂ : IsCanonicalSyndrome m b₂) :
    packBitSyndrome m b₁ = packBitSyndrome m b₂ ↔ b₁ = b₂ :=
  packBitSyndrome_eq_iff_of_fixed m
    (canonicalizeSyndrome_eq_self hc₁)
    (canonicalizeSyndrome_eq_self hc₂)

/-- Итоговая связка смежных классов и битовых строк при `2 ≤ m`:
    две матрицы `repMatrix m b₁` и `repMatrix m b₂` лежат в одном смежном классе
    по порождённой решётке тогда и только тогда, когда совпадают битовые строки
    длины `quotientIndexLog2 m` их нормализованных синдромов. -/
theorem coset_iff_packBitSyndrome_canonicalize_eq (m : Nat) (hm : 2 ≤ m)
    (b₁ b₂ : BitSyndrome m) :
    InGeneratedLattice m
      (EvenClifford05ExactQuotient.matSub (repMatrix m b₁) (repMatrix m b₂)) ↔
    packBitSyndrome m (canonicalizeSyndrome m b₁) =
      packBitSyndrome m (canonicalizeSyndrome m b₂) := by
  rw [repMatrix_coset_iff_canonicalize_eq m hm b₁ b₂,
    ← packBitSyndrome_eq_iff_of_fixed m
      (canonicalizeSyndrome_idem_local m b₁)
      (canonicalizeSyndrome_idem_local m b₂)]

section AuditModule6

/-- Внутренняя идемпотентность `canonicalizeSyndrome m`: не зависит от
    внешних имён лемм в файле и работает как для пропозиционального, так и
    для булева ветвления в полях `BitSyndrome m`. -/
private theorem canonicalizeSyndrome_idem_local (m : Nat) (b : BitSyndrome m) :
    canonicalizeSyndrome m (canonicalizeSyndrome m b) =
      canonicalizeSyndrome m b := by
  cases b
  simp only [canonicalizeSyndrome]
  congr 1
  · funext i j
    split <;> simp_all
  · funext i j
    split <;> simp_all
  · split <;> simp_all

/-- Равенство плоских битовых записей `packBitSyndrome m b₁ = packBitSyndrome m b₂`
    равносильно покомпонентному совпадению всех независимых битовых слотов:
    `pairUpper` и `pairCross` при `i.val < j.val`, `antiBit` при всех `i : Fin m`
    и `tauBit`. -/
theorem packBitSyndrome_eq_iff (m : Nat) (b₁ b₂ : BitSyndrome m) :
    packBitSyndrome m b₁ = packBitSyndrome m b₂ ↔
      (∀ i j : Fin m, i.val < j.val → b₁.pairUpper i j = b₂.pairUpper i j) ∧
      (∀ i j : Fin m, i.val < j.val → b₁.pairCross i j = b₂.pairCross i j) ∧
      (∀ i : Fin m, b₁.antiBit i = b₂.antiBit i) ∧
      b₁.tauBit = b₂.tauBit := by
  unfold packBitSyndrome
  constructor
  · intro h
    have hlen123 :
        (packTri m b₁.pairUpper m (Nat.le_refl m) ++
          packTri m b₁.pairCross m (Nat.le_refl m) ++
          packVec m b₁.antiBit m (Nat.le_refl m)).length =
        (packTri m b₂.pairUpper m (Nat.le_refl m) ++
          packTri m b₂.pairCross m (Nat.le_refl m) ++
          packVec m b₂.antiBit m (Nat.le_refl m)).length := by
      simp only [List.length_append, length_packTri, length_packVec]
    obtain ⟨h123, htauList⟩ := append_eq_of_length_eq hlen123 h
    simp only [List.cons.injEq, and_true] at htauList
    have hlen12 :
        (packTri m b₁.pairUpper m (Nat.le_refl m) ++
          packTri m b₁.pairCross m (Nat.le_refl m)).length =
        (packTri m b₂.pairUpper m (Nat.le_refl m) ++
          packTri m b₂.pairCross m (Nat.le_refl m)).length := by
      simp only [List.length_append, length_packTri]
    obtain ⟨h12, hantiList⟩ := append_eq_of_length_eq hlen12 h123
    have hlen1 :
        (packTri m b₁.pairUpper m (Nat.le_refl m)).length =
        (packTri m b₂.pairUpper m (Nat.le_refl m)).length := by
      rw [length_packTri, length_packTri]
    obtain ⟨hupList, hcrList⟩ := append_eq_of_length_eq hlen1 h12
    exact ⟨(packTri_full_eq_iff m b₁.pairUpper b₂.pairUpper).mp hupList,
      (packTri_full_eq_iff m b₁.pairCross b₂.pairCross).mp hcrList,
      (packVec_full_eq_iff m b₁.antiBit b₂.antiBit).mp hantiList,
      htauList⟩
  · rintro ⟨hup, hcr, hanti, htau⟩
    rw [(packTri_full_eq_iff m b₁.pairUpper b₂.pairUpper).mpr hup,
      (packTri_full_eq_iff m b₁.pairCross b₂.pairCross).mpr hcr,
      (packVec_full_eq_iff m b₁.antiBit b₂.antiBit).mpr hanti,
      htau]

/-- На неподвижных точках `canonicalizeSyndrome m` плоская битовая упаковка
    `packBitSyndrome m` инъективна: равенство битовых строк длины
    `quotientIndexLog2 m` равносильно равенству структур `b₁ = b₂`. -/
theorem packBitSyndrome_eq_iff_of_fixed (m : Nat)
    {b₁ b₂ : BitSyndrome m}
    (hcan₁ : canonicalizeSyndrome m b₁ = b₁)
    (hcan₂ : canonicalizeSyndrome m b₂ = b₂) :
    packBitSyndrome m b₁ = packBitSyndrome m b₂ ↔ b₁ = b₂ := by
  constructor
  · intro hpack
    obtain ⟨hup, hcr, hanti, htau⟩ := (packBitSyndrome_eq_iff m b₁ b₂).mp hpack
    rw [← hcan₁, ← hcan₂]
    cases b₁
    cases b₂
    simp only [canonicalizeSyndrome]
    congr 1
    · funext i j
      split <;> first | rfl | exact hup i j (by assumption) | exact hup i j (of_decide_eq_true (by assumption))
    · funext i j
      split <;> first | rfl | exact hcr i j (by assumption) | exact hcr i j (of_decide_eq_true (by assumption))
    · funext i
      exact hanti i
    · split <;> first | rfl | exact htau
  · intro heq
    rw [heq]

/-- Вариант инъективности `packBitSyndrome m` для предикативной формы
    `IsCanonicalSyndrome m`. -/
theorem packBitSyndrome_eq_iff_of_isCanonical (m : Nat)
    {b₁ b₂ : BitSyndrome m}
    (hc₁ : IsCanonicalSyndrome m b₁)
    (hc₂ : IsCanonicalSyndrome m b₂) :
    packBitSyndrome m b₁ = packBitSyndrome m b₂ ↔ b₁ = b₂ :=
  packBitSyndrome_eq_iff_of_fixed m
    (canonicalizeSyndrome_eq_self hc₁)
    (canonicalizeSyndrome_eq_self hc₂)

/-- Итоговая связка смежных классов и битовых строк при `2 ≤ m`:
    две матрицы `repMatrix m b₁` и `repMatrix m b₂` лежат в одном смежном классе
    по порождённой решётке тогда и только тогда, когда совпадают битовые строки
    длины `quotientIndexLog2 m` их нормализованных синдромов. -/
theorem coset_iff_packBitSyndrome_canonicalize_eq (m : Nat) (hm : 2 ≤ m)
    (b₁ b₂ : BitSyndrome m) :
    InGeneratedLattice m
      (EvenClifford05ExactQuotient.matSub (repMatrix m b₁) (repMatrix m b₂)) ↔
    packBitSyndrome m (canonicalizeSyndrome m b₁) =
      packBitSyndrome m (canonicalizeSyndrome m b₂) := by
  rw [repMatrix_coset_iff_canonicalize_eq m hm b₁ b₂,
    ← packBitSyndrome_eq_iff_of_fixed m
      (canonicalizeSyndrome_idem_local m b₁)
      (canonicalizeSyndrome_idem_local m b₂)]

section AuditModule6

/-- Внутренняя идемпотентность `canonicalizeSyndrome m`: не зависит от
    внешних имён лемм в файле и работает как для пропозиционального, так и
    для булева ветвления в полях `BitSyndrome m`. -/
private theorem canonicalizeSyndrome_idem_local (m : Nat) (b : BitSyndrome m) :
    canonicalizeSyndrome m (canonicalizeSyndrome m b) =
      canonicalizeSyndrome m b := by
  cases b
  simp only [canonicalizeSyndrome]
  congr 1
  · funext i j
    split <;> simp_all
  · funext i j
    split <;> simp_all
  · split <;> simp_all

/-- Равенство плоских битовых записей `packBitSyndrome m b₁ = packBitSyndrome m b₂`
    равносильно покомпонентному совпадению всех независимых битовых слотов:
    `pairUpper` и `pairCross` при `i.val < j.val`, `antiBit` при всех `i : Fin m`
    и `tauBit`. -/
theorem packBitSyndrome_eq_iff (m : Nat) (b₁ b₂ : BitSyndrome m) :
    packBitSyndrome m b₁ = packBitSyndrome m b₂ ↔
      (∀ i j : Fin m, i.val < j.val → b₁.pairUpper i j = b₂.pairUpper i j) ∧
      (∀ i j : Fin m, i.val < j.val → b₁.pairCross i j = b₂.pairCross i j) ∧
      (∀ i : Fin m, b₁.antiBit i = b₂.antiBit i) ∧
      b₁.tauBit = b₂.tauBit := by
  unfold packBitSyndrome
  constructor
  · intro h
    have hlen123 :
        (packTri m b₁.pairUpper m (Nat.le_refl m) ++
          packTri m b₁.pairCross m (Nat.le_refl m) ++
          packVec m b₁.antiBit m (Nat.le_refl m)).length =
        (packTri m b₂.pairUpper m (Nat.le_refl m) ++
          packTri m b₂.pairCross m (Nat.le_refl m) ++
          packVec m b₂.antiBit m (Nat.le_refl m)).length := by
      simp only [List.length_append, length_packTri, length_packVec]
    obtain ⟨h123, htauList⟩ := append_eq_of_length_eq hlen123 h
    simp only [List.cons.injEq, and_true] at htauList
    have hlen12 :
        (packTri m b₁.pairUpper m (Nat.le_refl m) ++
          packTri m b₁.pairCross m (Nat.le_refl m)).length =
        (packTri m b₂.pairUpper m (Nat.le_refl m) ++
          packTri m b₂.pairCross m (Nat.le_refl m)).length := by
      simp only [List.length_append, length_packTri]
    obtain ⟨h12, hantiList⟩ := append_eq_of_length_eq hlen12 h123
    have hlen1 :
        (packTri m b₁.pairUpper m (Nat.le_refl m)).length =
        (packTri m b₂.pairUpper m (Nat.le_refl m)).length := by
      rw [length_packTri, length_packTri]
    obtain ⟨hupList, hcrList⟩ := append_eq_of_length_eq hlen1 h12
    exact ⟨(packTri_full_eq_iff m b₁.pairUpper b₂.pairUpper).mp hupList,
      (packTri_full_eq_iff m b₁.pairCross b₂.pairCross).mp hcrList,
      (packVec_full_eq_iff m b₁.antiBit b₂.antiBit).mp hantiList,
      htauList⟩
  · rintro ⟨hup, hcr, hanti, htau⟩
    rw [(packTri_full_eq_iff m b₁.pairUpper b₂.pairUpper).mpr hup,
      (packTri_full_eq_iff m b₁.pairCross b₂.pairCross).mpr hcr,
      (packVec_full_eq_iff m b₁.antiBit b₂.antiBit).mpr hanti,
      htau]

/-- На неподвижных точках `canonicalizeSyndrome m` плоская битовая упаковка
    `packBitSyndrome m` инъективна: равенство битовых строк длины
    `quotientIndexLog2 m` равносильно равенству структур `b₁ = b₂`. -/
theorem packBitSyndrome_eq_iff_of_fixed (m : Nat)
    {b₁ b₂ : BitSyndrome m}
    (hcan₁ : canonicalizeSyndrome m b₁ = b₁)
    (hcan₂ : canonicalizeSyndrome m b₂ = b₂) :
    packBitSyndrome m b₁ = packBitSyndrome m b₂ ↔ b₁ = b₂ := by
  constructor
  · intro hpack
    obtain ⟨hup, hcr, hanti, htau⟩ := (packBitSyndrome_eq_iff m b₁ b₂).mp hpack
    rw [← hcan₁, ← hcan₂]
    cases b₁
    cases b₂
    simp only [canonicalizeSyndrome]
    congr 1
    · funext i j
      split <;> first | rfl | exact hup i j (by assumption) | exact hup i j (of_decide_eq_true (by assumption))
    · funext i j
      split <;> first | rfl | exact hcr i j (by assumption) | exact hcr i j (of_decide_eq_true (by assumption))
    · funext i
      exact hanti i
    · split <;> first | rfl | exact htau
  · intro heq
    rw [heq]

/-- Вариант инъективности `packBitSyndrome m` для предикативной формы
    `IsCanonicalSyndrome m`. -/
theorem packBitSyndrome_eq_iff_of_isCanonical (m : Nat)
    {b₁ b₂ : BitSyndrome m}
    (hc₁ : IsCanonicalSyndrome m b₁)
    (hc₂ : IsCanonicalSyndrome m b₂) :
    packBitSyndrome m b₁ = packBitSyndrome m b₂ ↔ b₁ = b₂ :=
  packBitSyndrome_eq_iff_of_fixed m
    (canonicalizeSyndrome_eq_self hc₁)
    (canonicalizeSyndrome_eq_self hc₂)

/-- Итоговая связка смежных классов и битовых строк при `2 ≤ m`:
    две матрицы `repMatrix m b₁` и `repMatrix m b₂` лежат в одном смежном классе
    по порождённой решётке тогда и только тогда, когда совпадают битовые строки
    длины `quotientIndexLog2 m` их нормализованных синдромов. -/
theorem coset_iff_packBitSyndrome_canonicalize_eq (m : Nat) (hm : 2 ≤ m)
    (b₁ b₂ : BitSyndrome m) :
    InGeneratedLattice m
      (EvenClifford05ExactQuotient.matSub (repMatrix m b₁) (repMatrix m b₂)) ↔
    packBitSyndrome m (canonicalizeSyndrome m b₁) =
      packBitSyndrome m (canonicalizeSyndrome m b₂) := by
  rw [repMatrix_coset_iff_canonicalize_eq m hm b₁ b₂,
    ← packBitSyndrome_eq_iff_of_fixed m
      (canonicalizeSyndrome_idem_local m b₁)
      (canonicalizeSyndrome_idem_local m b₂)]

end AuditModule6




