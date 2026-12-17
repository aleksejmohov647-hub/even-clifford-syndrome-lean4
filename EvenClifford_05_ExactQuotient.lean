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
4. **Координатный синдром и арифметика индекса** (`SyndromeData`, `syndromeOf`,
   `SyndromeData.IsZero`, `quotientIndexLog2`, `quotientIndexLog2_decomp`,
   `cl40_index_log2_eq_50`, `syndromeOf_zero_iff_inGenerated`,
   `error_invisible_iff_in_generated`):
   `SyndromeData m` хранит вычеты `offSame`, `offCross`, `antiDiff` по модулю `2`
   и `antiBase = tauM m X % 4` (где `tauM m X = ∑_{u < m} X u (comp u)`, откуда
   `antiBase % 2 = (∑_{u < m} antiDiff u) % 2`), а обращение `syndromeOf` в
   нуль на `so(2 * m, ℤ)` равносильно принадлежности `InGeneratedLattice m`.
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

/-- Поэлементное совпадение `reconstructFromBlocks m X = X` для любой
    кососимметрической матрицы `X`. -/
theorem reconstructFromBlocks_eq_self (m : Nat) (X : Mat (2 * m)) (hSkew : IsSkew X) :
    reconstructFromBlocks m X = X := by
  funext i j
  by_cases hij : i = j
  · subst hij
    have hdiag : X i i = 0 := by have := hSkew i i; omega
    have hF0 : ∀ a b : Fin (2 * m), F a b i i = 0 := by
      intro a b
      have := F_skew a b i i
      omega
    unfold reconstructFromBlocks matAdd
    rw [hdiag, sumMat_apply, antidiagSum_apply m _ m (Nat.le_refl m)]
    have hoff0 : sumNat m (fun v => sumMat m v (fun u => offdiagBlock m X u v) i i) = 0 := by
      suffices ∀ r, sumNat r (fun v => sumMat m v (fun u => offdiagBlock m X u v) i i) = 0
        from this m
      intro r; induction r with
      | zero => rfl
      | succ k ih =>
        simp only [sumNat]
        rw [ih, Int.zero_add, sumMat_apply]
        suffices ∀ s, sumNat s (fun u => offdiagBlock m X u k i i) = 0 from this k
        intro s; induction s with
        | zero => rfl
        | succ l ihl =>
          simp only [sumNat]
          rw [ihl, Int.zero_add]
          unfold offdiagBlock
          by_cases hl : l < m <;> by_cases hk : k < m <;> simp [hl, hk, matAdd, matSmul, hF0]
    have hanti0 : sumNat m (fun u =>
        if hu : u < m then
          (if hu : u < m then X ⟨u, by omega⟩ (comp ⟨u, by omega⟩) else 0) * K ⟨u, by omega⟩ i i
        else 0) = 0 := by
      suffices ∀ r, sumNat r (fun u =>
          if hu : u < m then
            (if hu : u < m then X ⟨u, by omega⟩ (comp ⟨u, by omega⟩) else 0) * K ⟨u, by omega⟩ i i
          else 0) = 0
        from this m
      intro r; induction r with
      | zero => rfl
      | succ k ih =>
        simp only [sumNat]
        rw [ih, Int.zero_add]
        by_cases hk : k < m <;> simp [hk, K, hF0]
    rw [hoff0, hanti0]
    rfl
  · let pi := pairRep m i
    let pj := pairRep m j
    have hpi_lt : pi < m := by
      dsimp [pi, pairRep]; split <;> omega
    have hpj_lt : pj < m := by
      dsimp [pj, pairRep]; split <;> omega
    have hF_eval : ∀ a b : Fin (2 * m),
        F a b i j = if a = i ∧ b = j then 1 else if a = j ∧ b = i then -1 else 0 := by
      intro a b
      unfold F b2i
      by_cases hab : a = b
      · subst hab
        have h1 : ¬ (a = i ∧ a = j) := fun h => hij (h.1.symm.trans h.2)
        have h2 : ¬ (a = j ∧ a = i) := fun h => hij (h.2.symm.trans h.1)
        simp [h1, h2]
      · rw [fin_bne_true hab]
        by_cases hai : a = i <;> by_cases hbj : b = j <;>
          by_cases haj : a = j <;> by_cases hbi : b = i
               all_goals simp [hai, hbj, haj, hbi, hij, Ne.symm hij, fin_beq_false]
 
    have hpair_eq : ∀ (x : Fin (2 * m)),
        let px := pairRep m x
        x = ⟨px, by dsimp [px, pairRep]; split <;> omega⟩ ∨
        x = comp ⟨px, by dsimp [px, pairRep]; split <;> omega⟩ := by
      intro x
      dsimp [pairRep]
      by_cases hx : x.val < m
      · left; ext; simp [hx]
      · right; ext; simp [hx, comp]; omega
    have hrc : ∀ x : Fin (2 * m), pairRep m (comp x) = pairRep m x := by
      intro x; dsimp [pairRep, comp]
      by_cases h1 : x.val < m <;> by_cases h2 : 2 * m - 1 - x.val < m <;> omega
    unfold reconstructFromBlocks matAdd
    rw [sumMat_apply, antidiagSum_apply m _ m (Nat.le_refl m)]
    by_cases hsame : pi = pj
    · have hj_ci : j = comp i := by
        rcases hpair_eq i with hi | hi <;> rcases hpair_eq j with hj | hj
        · exfalso; apply hij; rw [hi, hj]; ext; exact hsame
        · rw [hi, hj]; ext; simp only [comp]; omega
        · rw [hi, hj, comp_comp]; ext; exact hsame.symm
        · exfalso; apply hij; rw [hi, hj]; ext; simp only [comp]; omega
      have hoff0 : sumNat m (fun v => sumMat m v (fun u => offdiagBlock m X u v) i j) = 0 := by
        suffices ∀ r, sumNat r (fun v => sumMat m v (fun u => offdiagBlock m X u v) i j) = 0
          from this m
        intro r; induction r with
        | zero => rfl
        | succ k ih =>
          simp only [sumNat]
          rw [ih, Int.zero_add, sumMat_apply]
          suffices ∀ s, s ≤ k → sumNat s (fun u => offdiagBlock m X u k i j) = 0
            from this k (Nat.le_refl k)
          intro s hs; induction s with
          | zero => rfl
          | succ l ihl =>
            simp only [sumNat]
            rw [ihl (by omega), Int.zero_add]
            unfold offdiagBlock
            by_cases hl : l < m
            · rw [dite_eq_left hl]
              by_cases hk : k < m
              · rw [dite_eq_left hk]
                have hlk : l ≠ k := by omega
                have hno : ∀ (a b : Fin (2 * m)), pairRep m a ≠ pairRep m b → F a b i j = 0 := by
                  intro a b hab
                  rw [hF_eval]
                  have h1 : ¬ (a = i ∧ b = j) := by
                    intro h; apply hab; rw [h.1, h.2]; exact hsame
                  have h2 : ¬ (a = j ∧ b = i) := by
                    intro h; apply hab; rw [h.1, h.2]; exact hsame.symm
                  simp [h1, h2]
                have hr1 : pairRep m (⟨l, by omega⟩ : Fin (2 * m)) = l := by
                  dsimp [pairRep]; simp [hl]
                have hr2 : pairRep m (⟨k, by omega⟩ : Fin (2 * m)) = k := by
                  dsimp [pairRep]; simp [hk]
                unfold matAdd matSmul
                rw [hno _ _ (by rw [hr1, hr2]; exact hlk),
                    hno _ _ (by rw [hrc, hrc, hr1, hr2]; exact hlk),
                    hno _ _ (by rw [hr1, hrc, hr2]; exact hlk),
                    hno _ _ (by rw [hrc, hr1, hr2]; exact hlk)]
                simp
              · simp [hk]
            · simp [hl]
      have hanti_single : sumNat m (fun u =>
          if hu : u < m then
            (if hu : u < m then X ⟨u, by omega⟩ (comp ⟨u, by omega⟩) else 0) * K ⟨u, by omega⟩ i j
          else 0) = X i j := by
        rw [sumNat_single m pi _ hpi_lt]
        · rw [dite_eq_left hpi_lt, dite_eq_left hpi_lt]
          let xp : Fin (2 * m) := ⟨pi, by omega⟩
          change X xp (comp xp) * K xp i j = X i j
          unfold K
          rw [hF_eval]
          rcases hpair_eq i with hi | hi
          · have hix : i = xp := hi
            have hjx : j = comp xp := by rw [hj_ci, hix]
            rw [hix, hjx]
            simp
          · have hix : i = comp xp := hi
            have hjx : j = xp := by rw [hj_ci, hix, comp_comp]
            rw [hix, hjx]
            have hne : xp ≠ comp xp := (comp_ne_self (by omega) xp).symm
            have hsk : X (comp xp) xp = - X xp (comp xp) := hSkew xp (comp xp)
            simp [hne, hne.symm, hsk, Int.mul_neg, Int.mul_one]
        · intro u hu hupi
          rw [dite_eq_left hu, dite_eq_left hu]
          unfold K
          rw [hF_eval]
          have h1 : ¬ ((⟨u, by omega⟩ : Fin (2 * m)) = i ∧ comp ⟨u, by omega⟩ = j) := by
            intro h
            apply hupi
            have := congrArg (pairRep m) h.1
            simpa [pairRep, hu] using this
          have h2 : ¬ ((⟨u, by omega⟩ : Fin (2 * m)) = j ∧ comp ⟨u, by omega⟩ = i) := by
            intro h
            apply hupi
            have := congrArg (pairRep m) h.1
            simp [pairRep, hu] at this
            exact this.trans hsame.symm
          simp [h1, h2]
      rw [hoff0, Int.zero_add, hanti_single]
    · have hanti0 : sumNat m (fun u =>
          if hu : u < m then
            (if hu : u < m then X ⟨u, by omega⟩ (comp ⟨u, by omega⟩) else 0) * K ⟨u, by omega⟩ i j
          else 0) = 0 := by
        suffices ∀ r, sumNat r (fun u =>
            if hu : u < m then
              (if hu : u < m then X ⟨u, by omega⟩ (comp ⟨u, by omega⟩) else 0) * K ⟨u, by omega⟩ i j
            else 0) = 0
          from this m
        intro r; induction r with
        | zero => rfl
        | succ k ih =>
          simp only [sumNat]
          rw [ih, Int.zero_add]
          by_cases hk : k < m
          · rw [dite_eq_left hk, dite_eq_left hk]
            unfold K
            rw [hF_eval]
            have h1 : ¬ ((⟨k, by omega⟩ : Fin (2 * m)) = i ∧ comp ⟨k, by omega⟩ = j) := by
              intro h; apply hsame
              rw [← h.1, ← h.2, hrc]
            have h2 : ¬ ((⟨k, by omega⟩ : Fin (2 * m)) = j ∧ comp ⟨k, by omega⟩ = i) := by
              intro h; apply hsame
              rw [← h.2, ← h.1, hrc]
            simp [h1, h2]
          · simp [hk]
      let u0 := if pi < pj then pi else pj
      let v0 := if pi < pj then pj else pi
      have hu0_lt : u0 < m := by dsimp [u0]; split <;> omega
      have hv0_lt : v0 < m := by dsimp [v0]; split <;> omega
      have huv0 : u0 < v0 := by dsimp [u0, v0]; split <;> omega
      have hoff_zero_other : ∀ u v : Nat, u < v → v < m → (u ≠ u0 ∨ v ≠ v0) →
          offdiagBlock m X u v i j = 0 := by
        intro u v huv hvm hne
        have hum : u < m := by omega
        unfold offdiagBlock
        rw [dite_eq_left hum, dite_eq_left hvm]
        have hno : ∀ (a b : Fin (2 * m)),
            pairRep m a = u → pairRep m b = v → F a b i j = 0 := by
          intro a b ha hb
          rw [hF_eval]
          have h1 : ¬ (a = i ∧ b = j) := by
            intro h
            have hpi_eq : pi = u := by dsimp [pi]; rw [← h.1, ha]
            have hpj_eq : pj = v := by dsimp [pj]; rw [← h.2, hb]
            rcases hne with hnu | hnv
            · apply hnu; dsimp [u0]; split <;> omega
            · apply hnv; dsimp [v0]; split <;> omega
          have h2 : ¬ (a = j ∧ b = i) := by
            intro h
            have hpj_eq : pj = u := by dsimp [pj]; rw [← h.1, ha]
            have hpi_eq : pi = v := by dsimp [pi]; rw [← h.2, hb]
            rcases hne with hnu | hnv
            · apply hnu; dsimp [u0]; split <;> omega
            · apply hnv; dsimp [v0]; split <;> omega
          simp [h1, h2]
        have hru : pairRep m (⟨u, by omega⟩ : Fin (2 * m)) = u := by
          dsimp [pairRep]; simp [hum]
        have hrv : pairRep m (⟨v, by omega⟩ : Fin (2 * m)) = v := by
          dsimp [pairRep]; simp [hvm]
        unfold matAdd matSmul
        rw [hno _ _ hru hrv,
            hno _ _ (by rw [hrc, hru]) (by rw [hrc, hrv]),
            hno _ _ hru (by rw [hrc, hrv]),
            hno _ _ (by rw [hrc, hru]) hrv]
        simp
      have hoff_hit : offdiagBlock m X u0 v0 i j = X i j := by
        unfold offdiagBlock
        rw [dite_eq_left hu0_lt, dite_eq_left hv0_lt]
        let xu : Fin (2 * m) := ⟨u0, by omega⟩
        let xv : Fin (2 * m) := ⟨v0, by omega⟩
        have hterm : ∀ (a b : Fin (2 * m)),
            X a b * F a b i j =
              if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then X i j else 0 := by
          intro a b
          rw [hF_eval]
          by_cases h1 : a = i ∧ b = j
          · rw [if_pos h1, if_pos (Or.inl h1), h1.1, h1.2, Int.mul_one]
          · by_cases h2 : a = j ∧ b = i
            · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2), h2.1, h2.2, hSkew i j]
              omega
            · rw [if_neg h1, if_neg h2, if_neg (fun h => h.elim h1 h2), Int.mul_zero]
        unfold matAdd matSmul
        rw [hterm xu xv,
            hterm (comp xu) (comp xv),
            hterm xu (comp xv),
            hterm (comp xu) xv]
        have hxu_ne_cxu : xu ≠ comp xu := (comp_ne_self (by omega) xu).symm
        have hxv_ne_cxv : xv ≠ comp xv := (comp_ne_self (by omega) xv).symm
        have hux_vx : xu ≠ xv ∧ xu ≠ comp xv ∧ comp xu ≠ xv ∧ comp xu ≠ comp xv := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Fin.val h <;>
            dsimp [xu, xv, comp] at hv <;> omega
        by_cases hlt : pi < pj
        · have hpu : pi = u0 := by simp [u0, hlt]
          have hpv : pj = v0 := by simp [v0, hlt]
          rcases hpair_eq i with hi | hi <;> rcases hpair_eq j with hj | hj
          · have hix : i = xu := by rw [hi]; ext; exact hpu
            have hjx : j = xv := by rw [hj]; ext; exact hpv
            rw [hix, hjx]
            simp [hxu_ne_cxu, hxv_ne_cxv, hux_vx.1, hux_vx.2.1, hux_vx.2.2.1, hux_vx.2.2.2,
                  hxu_ne_cxu.symm, hxv_ne_cxv.symm, hux_vx.1.symm, hux_vx.2.1.symm,
                  hux_vx.2.2.1.symm, hux_vx.2.2.2.symm]
          · have hix : i = xu := by rw [hi]; ext; exact hpu
            have hjx : j = comp xv := by rw [hj]; congr 1; ext; exact hpv
            rw [hix, hjx]
            simp [hxu_ne_cxu, hxv_ne_cxv, hux_vx.1, hux_vx.2.1, hux_vx.2.2.1, hux_vx.2.2.2,
                  hxu_ne_cxu.symm, hxv_ne_cxv.symm, hux_vx.1.symm, hux_vx.2.1.symm,
                  hux_vx.2.2.1.symm, hux_vx.2.2.2.symm]
          · have hix : i = comp xu := by rw [hi]; congr 1; ext; exact hpu
            have hjx : j = xv := by rw [hj]; ext; exact hpv
            rw [hix, hjx]
            simp [hxu_ne_cxu, hxv_ne_cxv, hux_vx.1, hux_vx.2.1, hux_vx.2.2.1, hux_vx.2.2.2,
                  hxu_ne_cxu.symm, hxv_ne_cxv.symm, hux_vx.1.symm, hux_vx.2.1.symm,
                  hux_vx.2.2.1.symm, hux_vx.2.2.2.symm]
          · have hix : i = comp xu := by rw [hi]; congr 1; ext; exact hpu
            have hjx : j = comp xv := by rw [hj]; congr 1; ext; exact hpv
            rw [hix, hjx]
            simp [hxu_ne_cxu, hxv_ne_cxv, hux_vx.1, hux_vx.2.1, hux_vx.2.2.1, hux_vx.2.2.2,
                  hxu_ne_cxu.symm, hxv_ne_cxv.symm, hux_vx.1.symm, hux_vx.2.1.symm,
                  hux_vx.2.2.1.symm, hux_vx.2.2.2.symm]
        · have hpu : pj = u0 := by simp [u0, hlt]
          have hpv : pi = v0 := by simp [v0, hlt]
          rcases hpair_eq j with hj | hj <;> rcases hpair_eq i with hi | hi
          · have hjx : j = xu := by rw [hj]; ext; exact hpu
            have hix : i = xv := by rw [hi]; ext; exact hpv
            rw [hix, hjx]
            simp [hxu_ne_cxu, hxv_ne_cxv, hux_vx.1, hux_vx.2.1, hux_vx.2.2.1, hux_vx.2.2.2,
                  hxu_ne_cxu.symm, hxv_ne_cxv.symm, hux_vx.1.symm, hux_vx.2.1.symm,
                  hux_vx.2.2.1.symm, hux_vx.2.2.2.symm]
          · have hjx : j = xu := by rw [hj]; ext; exact hpu
            have hix : i = comp xv := by rw [hi]; congr 1; ext; exact hpv
            rw [hix, hjx]
            simp [hxu_ne_cxu, hxv_ne_cxv, hux_vx.1, hux_vx.2.1, hux_vx.2.2.1, hux_vx.2.2.2,
                  hxu_ne_cxu.symm, hxv_ne_cxv.symm, hux_vx.1.symm, hux_vx.2.1.symm,
                  hux_vx.2.2.1.symm, hux_vx.2.2.2.symm]
          · have hjx : j = comp xu := by rw [hj]; congr 1; ext; exact hpu
            have hix : i = xv := by rw [hi]; ext; exact hpv
            rw [hix, hjx]
            simp [hxu_ne_cxu, hxv_ne_cxv, hux_vx.1, hux_vx.2.1, hux_vx.2.2.1, hux_vx.2.2.2,
                  hxu_ne_cxu.symm, hxv_ne_cxv.symm, hux_vx.1.symm, hux_vx.2.1.symm,
                  hux_vx.2.2.1.symm, hux_vx.2.2.2.symm]
          · have hjx : j = comp xu := by rw [hj]; congr 1; ext; exact hpu
            have hix : i = comp xv := by rw [hi]; congr 1; ext; exact hpv
            rw [hix, hjx]
            simp [hxu_ne_cxu, hxv_ne_cxv, hux_vx.1, hux_vx.2.1, hux_vx.2.2.1, hux_vx.2.2.2,
                  hxu_ne_cxu.symm, hxv_ne_cxv.symm, hux_vx.1.symm, hux_vx.2.1.symm,
                  hux_vx.2.2.1.symm, hux_vx.2.2.2.symm]
      have hoff_single :
          sumNat m (fun v => sumMat m v (fun u => offdiagBlock m X u v) i j) = X i j := by
        rw [sumNat_single m v0 _ hv0_lt]
        · rw [sumMat_apply, sumNat_single v0 u0 _ huv0]
          · exact hoff_hit
          · intro u hu hne
            exact hoff_zero_other u v0 hu hv0_lt (Or.inl hne)
        · intro v hv hne
          rw [sumMat_apply]
          suffices ∀ s, s ≤ v → sumNat s (fun u => offdiagBlock m X u v i j) = 0
            from this v (Nat.le_refl v)
          intro s hs; induction s with
          | zero => rfl
          | succ l ihl =>
            simp only [sumNat]
            rw [ihl (by omega), Int.zero_add]
            exact hoff_zero_other l v (by omega) hv (Or.inr hne)
      rw [hoff_single, hanti0, Int.add_zero]
