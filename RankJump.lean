/-!
# RankJump: Симметрийный пробой и выход за пределы `so(W_n)`
Автономный верифицированный модуль на чистом ядре Lean 4 (`Init`).
-/

namespace CliffordOdd.RankJump

/-- Индекс в гиперкубе `𝔽₂ⁿ` (`0 .. 2^n - 1`). -/
abbrev CubeIdx (n : Nat) := Fin (2 ^ n)

/-- Размерность подпространства различения `W_n = ⟨e_0, e_ω⟩⊥`. -/
def workDim (n : Nat) : Nat := 2 ^ n - 2

/-- Индекс базисного вектора в `W_n` (`0 .. 2^n - 3`). -/
abbrev WorkIdx (n : Nat) := Fin (workDim n)

/-- Побитовый XOR индексов гиперкуба. -/
def xorIdx {n : Nat} (x y : CubeIdx n) : CubeIdx n :=
  ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

/-- Маска внутреннего объёма `W_n`: исключает скаляр `0` и псевдоскаляр `ω = 2^n - 1`. -/
def inWorkMask {n : Nat} (x : CubeIdx n) : Bool :=
  decide (0 < x.val ∧ x.val + 1 < 2 ^ n)

/-- Вложение рабочего индекса `j : WorkIdx n` в гиперкуб (`j ↦ j + 1`). -/
def embedWork {n : Nat} (j : WorkIdx n) : CubeIdx n :=
  ⟨j.val + 1, by have hj : j.val < 2 ^ n - 2 := j.isLt; omega⟩

theorem inWorkMask_embedWork {n : Nat} (j : WorkIdx n) :
    inWorkMask (embedWork j) = true := by
  dsimp [inWorkMask, embedWork]
  have hj : j.val < 2 ^ n - 2 := j.isLt
  simp only [decide_eq_true_eq]; omega

/-- Генератор `e_a` (`2^a`) в гиперкубе `𝔽₂ⁿ`. -/
def genIdx {n : Nat} (a : Fin n) : CubeIdx n :=
  ⟨2 ^ a.val, Nat.pow_lt_pow_right (by decide) a.isLt⟩

/-- Знаковая 2-коцепь `𝔽₂ⁿ × 𝔽₂ⁿ → {±1}`. -/
def SignCochain (n : Nat) := CubeIdx n → CubeIdx n → Int

/-- Строгая знаковость и нормировка 2-коцепи (`F(x, y) ∈ {±1}`, `F(0, x) = F(x, 0) = 1`). -/
def IsValidCochain {n : Nat} (F : SignCochain n) : Prop :=
  (∀ x y : CubeIdx n, F x y = 1 ∨ F x y = -1) ∧
  (∀ x : CubeIdx n, F ⟨0, Nat.two_pow_pos n⟩ x = 1 ∧ F x ⟨0, Nat.two_pow_pos n⟩ = 1)

/-- Нормированная 1-коцепь (знаковая калибровка `s : 𝔽₂ⁿ → {±1}`, `s(0) = 1`). -/
def SignGauge (n : Nat) := CubeIdx n → Int

def IsValidGauge {n : Nat} (s : SignGauge n) : Prop :=
  (∀ x : CubeIdx n, s x = 1 ∨ s x = -1) ∧ s ⟨0, Nat.two_pow_pos n⟩ = 1

/-- Калибровочное преобразование `F^s(x, y) = s(x) s(y) s(x ⊕ y) F(x, y)`. -/
def applyGauge {n : Nat} (s : SignGauge n) (F : SignCochain n) : SignCochain n :=
  fun x y => s x * s y * s (xorIdx x y) * F x y

/-- Целочисленная матрица размера `workDim n × workDim n`. -/
def WorkMat (n : Nat) := WorkIdx n → WorkIdx n → Int

/-- Сжатый оператор левого умножения `L_a^{(F)} = P_W L_a P_W`. -/
def compressedL {n : Nat} (F : SignCochain n) (a : Fin n) : WorkMat n :=
  fun i j => if xorIdx (genIdx a) (embedWork j) = embedWork i then F (genIdx a) (embedWork j) else 0

/-- Сжатый оператор правого умножения `R_b^{(F)} = P_W R_b P_W`. -/
def compressedR {n : Nat} (F : SignCochain n) (b : Fin n) : WorkMat n :=
  fun i j => if xorIdx (embedWork j) (genIdx b) = embedWork i then F (embedWork j) (genIdx b) else 0

 /-- Калибровочное преобразование сохраняет знаковость и нормировку 2-коцепи (`IsValidCochain`). -/
theorem applyGauge_isValid {n : Nat} {s : SignGauge n} {F : SignCochain n}
    (hs : IsValidGauge s) (hF : IsValidCochain F) :
    IsValidCochain (applyGauge s F) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · dsimp [applyGauge]
    rcases hs.1 x with h1 | h1 <;> rcases hs.1 y with h2 | h2 <;>
    rcases hs.1 (xorIdx x y) with h3 | h3 <;> rcases hF.1 x y with h4 | h4 <;>
    simp [h1, h2, h3, h4]
  · have hx0 : xorIdx ⟨0, Nat.two_pow_pos n⟩ x = x := by
      apply Fin.ext; dsimp [xorIdx]; exact Nat.zero_xor x.val
    have h0x : xorIdx x ⟨0, Nat.two_pow_pos n⟩ = x := by
      apply Fin.ext; dsimp [xorIdx]; exact Nat.xor_zero x.val
    have hsq : s x * s x = 1 := by rcases hs.1 x with h | h <;> simp [h]
    dsimp [applyGauge]
    rw [hx0, h0x, hs.2, (hF.2 x).1, (hF.2 x).2]
    refine ⟨?_, ?_⟩
    · calc 1 * s x * s x * 1 = s x * s x := by simp
           _ = 1 := hsq
    · calc s x * 1 * s x * 1 = s x * s x := by simp
           _ = 1 := hsq

/-- Матричное умножение на подпространстве различения `W_n`. -/
def matMul {n : Nat} (A B : WorkMat n) : WorkMat n :=
  fun i j => Fin.foldl (workDim n) (fun acc k => acc + A i k * B k j) 0

/-- Матричный коммутатор `[A, B] = AB - BA` на `W_n`. -/
def matComm {n : Nat} (A B : WorkMat n) : WorkMat n :=
  fun i j => matMul A B i j - matMul B A i j

/-- Антикоммутативность матричной скобки Ли: `[B, A] = -[A, B]`. -/
theorem matComm_anticomm {n : Nat} (A B : WorkMat n) (i j : WorkIdx n) :
    matComm B A i j = - matComm A B i j := by
  dsimp [matComm]; omega

/-- Вспомогательная лемма: свёртка `Fin.foldl` равна `0`, если все слагаемые равны `0`. -/
theorem foldl_all_zero (m : Nat) (f : Fin m → Int) (hzero : ∀ k : Fin m, f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = 0 := by
  have gen : ∀ (lim : Nat) (hlim : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlim⟩) 0 = 0 := by
    intro lim
    induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hlim
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hlim), hzero ⟨d, hlim⟩, Int.zero_add]
  exact gen m (Nat.le_refl m)

/-- Вспомогательная лемма: свёртка `Fin.foldl` с единственным ненулевым индексом `idx`. -/
theorem foldl_single_idx (m : Nat) (f : Fin m → Int) (idx : Nat)
    (hzero : ∀ k : Fin m, k.val ≠ idx → f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 =
      if h : idx < m then f ⟨idx, h⟩ else 0 := by
  have gen : ∀ (lim : Nat) (hlim : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlim⟩) 0 =
      if h : idx < lim then f ⟨idx, Nat.lt_of_lt_of_le h hlim⟩ else 0 := by
    intro lim
    induction lim with
    | zero => intro _; simp [Fin.foldl]
    | succ d ih =>
      intro hlim
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hlim)]
      by_cases hlast : d = idx
      · subst hlast
        have h1 : ¬ (d < d) := Nat.lt_irrefl d
        have h2 : d < d + 1 := Nat.lt_succ_self d
        rw [dite_eq_right h1, dite_eq_left h2, Int.zero_add]
      · have hfk : f ⟨d, hlim⟩ = 0 := hzero ⟨d, hlim⟩ hlast
        rw [hfk, Int.add_zero]
        by_cases hprev : idx < d
        · have hcurr : idx < d + 1 := Nat.lt_succ_of_lt hprev
          rw [dite_eq_left hprev, dite_eq_left hcurr]
        · have hcurr : ¬ (idx < d + 1) := by omega
          rw [dite_eq_right hprev, dite_eq_right hcurr]
  exact gen m (Nat.le_refl m)

/-- Общая теорема умножения произвольной матрицы `A` справа на сжатый мономиальный
    оператор `B_{k, col} = if shift col = embedWork k then weight col else 0` на `W_n`. -/
theorem matMul_compressed_right {n : Nat} (A : WorkMat n)
    (shift : WorkIdx n → CubeIdx n) (weight : WorkIdx n → Int) (i j : WorkIdx n) :
    matMul A (fun k col => if shift col = embedWork k then weight col else 0) i j =
      if h : inWorkMask (shift j) = true then
        A i ⟨(shift j).val - 1, by
          dsimp [inWorkMask, workDim] at h ⊢; simp only [decide_eq_true_eq] at h; omega⟩ * weight j
      else 0 := by
  dsimp [matMul]
  by_cases hmask : inWorkMask (shift j) = true
  · have hbounds : (shift j).val - 1 < workDim n := by
      dsimp [inWorkMask, workDim] at hmask ⊢; simp only [decide_eq_true_eq] at hmask; omega
    rw [foldl_single_idx (workDim n)
      (fun k => A i k * (if shift j = embedWork k then weight j else 0)) ((shift j).val - 1)]
    · rw [dite_eq_left hbounds, dite_eq_left hmask]
      have hk_eq : embedWork ⟨(shift j).val - 1, hbounds⟩ = shift j := by
        apply Fin.ext; dsimp [embedWork, inWorkMask] at hmask ⊢
        simp only [decide_eq_true_eq] at hmask; omega
      rw [hk_eq, ite_eq_left rfl]
    · intro k hne
      rw [ite_eq_right, Int.mul_zero]
      intro heq; apply hne
      have hv := congrArg Fin.val heq
      dsimp [embedWork, inWorkMask] at hv hmask; simp only [decide_eq_true_eq] at hmask; omega
  · rw [foldl_all_zero, dite_eq_right hmask]
    intro k
    rw [ite_eq_right, Int.mul_zero]
    intro heq; apply hmask; rw [heq]; exact inWorkMask_embedWork k

/-- Точная формула произведения `(L_a^{(F)} * R_b^{(F)})_{i, j}` на `W_n`. -/
theorem matMul_LR_entry {n : Nat} (F : SignCochain n) (a b : Fin n) (i j : WorkIdx n) :
    matMul (compressedL F a) (compressedR F b) i j =
      if xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i ∧
         inWorkMask (xorIdx (embedWork j) (genIdx b)) = true then
        F (genIdx a) (xorIdx (embedWork j) (genIdx b)) * F (embedWork j) (genIdx b)
      else 0 := by
  unfold compressedR
  rw [matMul_compressed_right (compressedL F a)
    (fun col => xorIdx (embedWork col) (genIdx b)) (fun col => F (embedWork col) (genIdx b)) i j]
  by_cases hmask : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true
  · rw [dite_eq_left hmask]
    have hk_eq : embedWork ⟨(xorIdx (embedWork j) (genIdx b)).val - 1, by
        dsimp [inWorkMask, workDim] at hmask ⊢; simp only [decide_eq_true_eq] at hmask; omega⟩ =
        xorIdx (embedWork j) (genIdx b) := by
      apply Fin.ext; dsimp [embedWork, inWorkMask] at hmask ⊢
      simp only [decide_eq_true_eq] at hmask; omega
    dsimp [compressedL]; rw [hk_eq]
    have hassoc : xorIdx (genIdx a) (xorIdx (embedWork j) (genIdx b)) =
        xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) := by
      apply Fin.ext; dsimp [xorIdx]; exact (Nat.xor_assoc _ _ _).symm
    rw [hassoc]
    by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
    · rw [ite_eq_left hi, ite_eq_left ⟨hi, hmask⟩]
    · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.1), Int.zero_mul]
  · rw [dite_eq_right hmask, ite_eq_right (fun h => hmask h.2)]

/-- Точная формула произведения `(R_b^{(F)} * L_a^{(F)})_{i, j}` на `W_n`. -/
theorem matMul_RL_entry {n : Nat} (F : SignCochain n) (a b : Fin n) (i j : WorkIdx n) :
    matMul (compressedR F b) (compressedL F a) i j =
      if xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i ∧
         inWorkMask (xorIdx (genIdx a) (embedWork j)) = true then
        F (xorIdx (genIdx a) (embedWork j)) (genIdx b) * F (genIdx a) (embedWork j)
      else 0 := by
  unfold compressedL
  rw [matMul_compressed_right (compressedR F b)
    (fun col => xorIdx (genIdx a) (embedWork col)) (fun col => F (genIdx a) (embedWork col)) i j]
  by_cases hmask : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true
  · rw [dite_eq_left hmask]
    have hk_eq : embedWork ⟨(xorIdx (genIdx a) (embedWork j)).val - 1, by
        dsimp [inWorkMask, workDim] at hmask ⊢; simp only [decide_eq_true_eq] at hmask; omega⟩ =
        xorIdx (genIdx a) (embedWork j) := by
      apply Fin.ext; dsimp [embedWork, inWorkMask] at hmask ⊢
      simp only [decide_eq_true_eq] at hmask; omega
    dsimp [compressedR]; rw [hk_eq]
    by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
    · rw [ite_eq_left hi, ite_eq_left ⟨hi, hmask⟩]
    · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.1), Int.zero_mul]
  · rw [dite_eq_right hmask, ite_eq_right (fun h => hmask h.2)]

/-- Точная формула матричного элемента коммутатора `[L_a^{(F)}, R_b^{(F)}]_{i, j}` на `W_n`. -/
theorem matComm_LR_entry {n : Nat} (F : SignCochain n) (a b : Fin n) (i j : WorkIdx n) :
    matComm (compressedL F a) (compressedR F b) i j =
      if xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i then
        (if inWorkMask (xorIdx (embedWork j) (genIdx b)) = true then
          F (genIdx a) (xorIdx (embedWork j) (genIdx b)) * F (embedWork j) (genIdx b)
        else 0) -
        (if inWorkMask (xorIdx (genIdx a) (embedWork j)) = true then
          F (xorIdx (genIdx a) (embedWork j)) (genIdx b) * F (genIdx a) (embedWork j)
        else 0)
      else 0 := by
  dsimp [matComm]; rw [matMul_LR_entry, matMul_RL_entry]
  by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
  · rw [ite_eq_left hi]
    by_cases hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true
    · rw [ite_eq_left ⟨hi, hR⟩, ite_eq_left hR]
      by_cases hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true
      · rw [ite_eq_left ⟨hi, hL⟩, ite_eq_left hL]
      · rw [ite_eq_right (fun h => hL h.2), ite_eq_right hL]
    · rw [ite_eq_right (fun h => hR h.2), ite_eq_right hR]
      by_cases hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true
      · rw [ite_eq_left ⟨hi, hL⟩, ite_eq_left hL]
      · rw [ite_eq_right (fun h => hL h.2), ite_eq_right hL]
  · rw [ite_eq_right hi, ite_eq_right (fun h => hi h.1), ite_eq_right (fun h => hi h.1)]; rfl

/-- 3-кограница `(∂F)(x, y, z) = F(y, z) F(x ⊕ y, z) F(x, y ⊕ z) F(x, y)` в `{±1}`. -/
def coboundary3 {n : Nat} (F : SignCochain n) (x y z : CubeIdx n) : Int :=
  F y z * F (xorIdx x y) z * F x (xorIdx y z) * F x y

/-- Кососимметричность целочисленной матрицы на произвольном типе индексов `ι`. -/
def IsSkewMat {ι : Type} (M : ι → ι → Int) : Prop :=
  ∀ i j, M j i = -M i j

private theorem gauge_prod_cancel_LR (sa sb sj smid si f1 f2 : Int)
    (ha : sa = 1 ∨ sa = -1) (hb : sb = 1 ∨ sb = -1) (hj : sj = 1 ∨ sj = -1)
    (hm : smid = 1 ∨ smid = -1) (hi : si = 1 ∨ si = -1) :
    (sa * smid * si * f1) * (sj * sb * smid * f2) = sa * sb * si * sj * (f1 * f2) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hj with rfl | rfl <;>
  rcases hm with rfl | rfl <;> rcases hi with rfl | rfl <;>
  simp only [Int.one_mul, Int.mul_one, Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem gauge_prod_cancel_RL (sa sb sj smid si f1 f2 : Int)
    (ha : sa = 1 ∨ sa = -1) (hb : sb = 1 ∨ sb = -1) (hj : sj = 1 ∨ sj = -1)
    (hm : smid = 1 ∨ smid = -1) (hi : si = 1 ∨ si = -1) :
    (smid * sb * si * f1) * (sa * sj * smid * f2) = sa * sb * si * sj * (f1 * f2) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hj with rfl | rfl <;>
  rcases hm with rfl | rfl <;> rcases hi with rfl | rfl <;>
  simp only [Int.one_mul, Int.mul_one, Int.neg_mul, Int.mul_neg, Int.neg_neg]

/-- Калибровочное сопряжение элемента коммутатора `[L_a^{(F^s)}, R_b^{(F^s)}]_{i, j}`. -/
theorem matComm_LR_applyGauge {n : Nat} (s : SignGauge n) (hs : IsValidGauge s)
    (F : SignCochain n) (a b : Fin n) (i j : WorkIdx n) :
    matComm (compressedL (applyGauge s F) a) (compressedR (applyGauge s F) b) i j =
      s (genIdx a) * s (genIdx b) * s (embedWork i) * s (embedWork j) *
        matComm (compressedL F a) (compressedR F b) i j := by
  rw [matComm_LR_entry (applyGauge s F), matComm_LR_entry F]
  by_cases hi : xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) = embedWork i
  · rw [ite_eq_left hi, ite_eq_left hi, ← hi]
    have hassoc : xorIdx (genIdx a) (xorIdx (embedWork j) (genIdx b)) =
        xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b) := by
      apply Fin.ext; dsimp [xorIdx]; exact (Nat.xor_assoc _ _ _).symm
    dsimp [applyGauge]; rw [hassoc]
    have ht1 := gauge_prod_cancel_LR (s (genIdx a)) (s (genIdx b)) (s (embedWork j))
      (s (xorIdx (embedWork j) (genIdx b)))
      (s (xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b)))
      (F (genIdx a) (xorIdx (embedWork j) (genIdx b))) (F (embedWork j) (genIdx b))
      (hs.1 _) (hs.1 _) (hs.1 _) (hs.1 _) (hs.1 _)
    have ht2 := gauge_prod_cancel_RL (s (genIdx a)) (s (genIdx b)) (s (embedWork j))
      (s (xorIdx (genIdx a) (embedWork j)))
      (s (xorIdx (xorIdx (genIdx a) (embedWork j)) (genIdx b)))
      (F (xorIdx (genIdx a) (embedWork j)) (genIdx b)) (F (genIdx a) (embedWork j))
      (hs.1 _) (hs.1 _) (hs.1 _) (hs.1 _) (hs.1 _)
    rw [ht1, ht2]
    by_cases hR : inWorkMask (xorIdx (embedWork j) (genIdx b)) = true
    · rw [ite_eq_left hR, ite_eq_left hR]
      by_cases hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true
      · rw [ite_eq_left hL, ite_eq_left hL]; exact (Int.mul_sub _ _ _).symm
      · rw [ite_eq_right hL, ite_eq_right hL, Int.sub_zero, Int.sub_zero]
    · rw [ite_eq_right hR, ite_eq_right hR]
      by_cases hL : inWorkMask (xorIdx (genIdx a) (embedWork j)) = true
      · rw [ite_eq_left hL, ite_eq_left hL]; simp only [Int.zero_sub, Int.mul_neg]
      · rw [ite_eq_right hL, ite_eq_right hL, Int.sub_self, Int.mul_zero]
  · rw [ite_eq_right hi, ite_eq_right hi, Int.mul_zero]

/-- Выход сжатого коммутатора за пределы `so(W_n)` при асимметричном дефекте `±2`. -/
theorem coboundary_defect_escapes_so {n : Nat} (F : SignCochain n) (a b : Fin n) (i j : WorkIdx n)
    (h1 : matComm (compressedL F a) (compressedR F b) i j = 2 ∨
          matComm (compressedL F a) (compressedR F b) i j = -2)
    (h2 : matComm (compressedL F a) (compressedR F b) j i = 0) :
    ¬ IsSkewMat (matComm (compressedL F a) (compressedR F b)) := by
  intro hSkew; have h := hSkew i j; rcases h1 with hm | hm <;> omega

/-- Калибровочная защита симметрийного пробоя относительно любой `s : SignGauge n`. -/
theorem applyGauge_preserves_escape_so {n : Nat}
    (s : SignGauge n) (hs : IsValidGauge s) (F : SignCochain n) (a b : Fin n) (i j : WorkIdx n)
    (h1 : matComm (compressedL F a) (compressedR F b) i j = 2 ∨
          matComm (compressedL F a) (compressedR F b) i j = -2)
    (h2 : matComm (compressedL F a) (compressedR F b) j i = 0) :
    ¬ IsSkewMat (matComm (compressedL (applyGauge s F) a) (compressedR (applyGauge s F) b)) := by
  apply coboundary_defect_escapes_so (applyGauge s F) a b i j
  · rw [matComm_LR_applyGauge s hs F a b i j]
    rcases hs.1 (genIdx a) with ha | ha <;> rcases hs.1 (genIdx b) with hb | hb <;>
    rcases hs.1 (embedWork i) with hi | hi <;> rcases hs.1 (embedWork j) with hj | hj <;>
    rcases h1 with hm | hm <;> simp [ha, hb, hi, hj, hm]
  · rw [matComm_LR_applyGauge s hs F a b j i, h2, Int.mul_zero]

/-- Асимметричный кубический твист `F_cub(x, y) = (-1)^{x_0 y_0 y_2}` (`∂F = (-1)^{x_0(y_0 z_2 ⊕ y_2 z_0)}`). -/
def cubicCochain (n : Nat) : SignCochain n := fun x y =>
  if (x.val % 2) * (y.val % 2) * ((y.val / 4) % 2) = 1 then -1 else 1

theorem cubicCochain_isValid (n : Nat) : IsValidCochain (cubicCochain n) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · unfold cubicCochain; split <;> simp
  · unfold cubicCochain; constructor <;> (split <;> simp_all)

/-- Канонические базисные оси `e₀` и `e₂` в `𝔽₂ⁿ` при `n ≥ 4`. -/
def axis0 {n : Nat} (hn : 4 ≤ n) : Fin n :=
  ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 4) hn⟩

def axis2 {n : Nat} (hn : 4 ≤ n) : Fin n :=
  ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 4) hn⟩

/-- Конструктивный симметрийный пробой `so(2^n - 2)` на кубическом твисте для всех `n ≥ 4`
    (неустранимый любой знаковой калибровкой `s`). -/
 private theorem two_pow_ge_16 (n : Nat) (hn : 4 ≤ n) : 16 ≤ 2 ^ n := by
  induction hn with
  | refl => decide
  | step _ ih => exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))

theorem cubic_twist_escapes_so_for_all_n_ge_4 (n : Nat) (hn : 4 ≤ n)
    (s : SignGauge n) (hs : IsValidGauge s) :
    ¬ IsSkewMat (matComm
      (compressedL (applyGauge s (cubicCochain n)) (axis0 hn))
      (compressedR (applyGauge s (cubicCochain n)) (axis2 hn))) := by
  have hpow : 16 ≤ 2 ^ n := two_pow_ge_16 n hn

  let i : WorkIdx n := ⟨2, by dsimp [workDim]; omega⟩
  let j : WorkIdx n := ⟨5, by dsimp [workDim]; omega⟩
  have hi : xorIdx (xorIdx (genIdx (axis0 hn)) (embedWork j)) (genIdx (axis2 hn)) = embedWork i := by
    apply Fin.ext; dsimp [xorIdx, genIdx, embedWork, axis0, axis2, i, j]
  have hj : xorIdx (xorIdx (genIdx (axis0 hn)) (embedWork i)) (genIdx (axis2 hn)) = embedWork j := by
    apply Fin.ext; dsimp [xorIdx, genIdx, embedWork, axis0, axis2, i, j]
  have hL_j : inWorkMask (xorIdx (genIdx (axis0 hn)) (embedWork j)) = true := by
    have hv : (xorIdx (genIdx (axis0 hn)) (embedWork j)).val = 7 := by
      dsimp [xorIdx, genIdx, embedWork, axis0, j]
    dsimp [inWorkMask]; rw [hv]; simp only [decide_eq_true_eq]; omega
  have hR_j : inWorkMask (xorIdx (embedWork j) (genIdx (axis2 hn))) = true := by
    have hv : (xorIdx (embedWork j) (genIdx (axis2 hn))).val = 2 := by
      dsimp [xorIdx, genIdx, embedWork, axis2, j]
    dsimp [inWorkMask]; rw [hv]; simp only [decide_eq_true_eq]; omega
  have hL_i : inWorkMask (xorIdx (genIdx (axis0 hn)) (embedWork i)) = true := by
    have hv : (xorIdx (genIdx (axis0 hn)) (embedWork i)).val = 2 := by
      dsimp [xorIdx, genIdx, embedWork, axis0, i]
    dsimp [inWorkMask]; rw [hv]; simp only [decide_eq_true_eq]; omega
  have hR_i : inWorkMask (xorIdx (embedWork i) (genIdx (axis2 hn))) = true := by
    have hv : (xorIdx (embedWork i) (genIdx (axis2 hn))).val = 7 := by
      dsimp [xorIdx, genIdx, embedWork, axis2, i]
    dsimp [inWorkMask]; rw [hv]; simp only [decide_eq_true_eq]; omega
  have hentry_ij : matComm (compressedL (cubicCochain n) (axis0 hn))
                           (compressedR (cubicCochain n) (axis2 hn)) i j = 0 := by
    rw [matComm_LR_entry, ite_eq_left hi, ite_eq_left hR_j, ite_eq_left hL_j]
    have hx1 : (genIdx (axis0 hn)).val = 1 := rfl
    have hx2 : (xorIdx (embedWork j) (genIdx (axis2 hn))).val = 2 := by
      dsimp [xorIdx, genIdx, embedWork, axis2, j]
    have hx3 : (embedWork j).val = 6 := rfl
    have hx4 : (genIdx (axis2 hn)).val = 4 := rfl
    have hx5 : (xorIdx (genIdx (axis0 hn)) (embedWork j)).val = 7 := by
      dsimp [xorIdx, genIdx, embedWork, axis0, j]
    unfold cubicCochain; rw [hx1, hx2, hx3, hx4, hx5]; decide
  have hentry_ji : matComm (compressedL (cubicCochain n) (axis0 hn))
                           (compressedR (cubicCochain n) (axis2 hn)) j i = -2 := by
    rw [matComm_LR_entry, ite_eq_left hj, ite_eq_left hR_i, ite_eq_left hL_i]
    have hx1 : (genIdx (axis0 hn)).val = 1 := rfl
    have hx2 : (xorIdx (embedWork i) (genIdx (axis2 hn))).val = 7 := by
      dsimp [xorIdx, genIdx, embedWork, axis2, i]
    have hx3 : (embedWork i).val = 3 := rfl
    have hx4 : (genIdx (axis2 hn)).val = 4 := rfl
    have hx5 : (xorIdx (genIdx (axis0 hn)) (embedWork i)).val = 2 := by
      dsimp [xorIdx, genIdx, embedWork, axis0, i]
    unfold cubicCochain; rw [hx1, hx2, hx3, hx4, hx5]; decide
  exact applyGauge_preserves_escape_so s hs (cubicCochain n) (axis0 hn) (axis2 hn) j i
    (Or.inr hentry_ji) hentry_ij

/-- Сводный сертификат модуля `RankJump`: валидность кубического твиста и калибровочно-защищённый
    симметрийный пробой `so(2^n - 2)` для всех `n ≥ 4`. -/
theorem rank_jump_law (n : Nat) (hn : 4 ≤ n) (s : SignGauge n) (hs : IsValidGauge s) :
    IsValidCochain (cubicCochain n) ∧
    ¬ IsSkewMat (matComm
      (compressedL (applyGauge s (cubicCochain n)) (axis0 hn))
      (compressedR (applyGauge s (cubicCochain n)) (axis2 hn))) :=
  ⟨cubicCochain_isValid n, cubic_twist_escapes_so_for_all_n_ge_4 n hn s hs⟩

/-- Симметричность целочисленной матрицы на произвольном типе индексов `ι`. -/
def IsSymMat {ι : Type} (M : ι → ι → Int) : Prop :=
  ∀ i j, M j i = M i j

/-- Всякая матрица с ненулевым диагональным элементом `M u u ≠ 0` лежит вне `so` (картановский сдвиг). -/
theorem not_isSkewMat_of_diag_nonzero {ι : Type} {M : ι → ι → Int} (u : ι) (hne : M u u ≠ 0) :
    ¬ IsSkewMat M := by
  intro hSkew; have h := hSkew u u; omega

/-- Элементарная симметрическая матрица `S_{u,v} = E_{u,v} + E_{v,u}` на `W_n` (`u ≠ v`). -/
def elemSym {n : Nat} (u v : WorkIdx n) : WorkMat n :=
  fun i j => (if i = u ∧ j = v then 1 else 0) + (if i = v ∧ j = u then 1 else 0)

/-- Элементарная кососимметрическая матрица `A_{u,v} = E_{u,v} - E_{v,u}` на `W_n` (`u ≠ v`). -/
def elemSkew {n : Nat} (u v : WorkIdx n) : WorkMat n :=
  fun i j => (if i = u ∧ j = v then 1 else 0) - (if i = v ∧ j = u then 1 else 0)

theorem elemSym_isSymMat {n : Nat} (u v : WorkIdx n) : IsSymMat (elemSym u v) := by
  intro i j; dsimp [elemSym]
  by_cases h1 : j = u ∧ i = v <;> by_cases h2 : j = v ∧ i = u
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h2.2, h2.1⟩, ite_eq_left ⟨h1.2, h1.1⟩]
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 ⟨h.2, h.1⟩),
        ite_eq_left ⟨h1.2, h1.1⟩]; omega
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left ⟨h2.2, h2.1⟩,
        ite_eq_right (fun h => h1 ⟨h.2, h.1⟩)]; omega
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h2 ⟨h.2, h.1⟩),
        ite_eq_right (fun h => h1 ⟨h.2, h.1⟩)]

theorem elemSkew_isSkewMat {n : Nat} (u v : WorkIdx n) : IsSkewMat (elemSkew u v) := by
  intro i j; dsimp [elemSkew]
  by_cases h1 : j = u ∧ i = v <;> by_cases h2 : j = v ∧ i = u
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h2.2, h2.1⟩, ite_eq_left ⟨h1.2, h1.1⟩]; omega
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 ⟨h.2, h.1⟩),
        ite_eq_left ⟨h1.2, h1.1⟩]; omega
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left ⟨h2.2, h2.1⟩,
        ite_eq_right (fun h => h1 ⟨h.2, h.1⟩)]; omega
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h2 ⟨h.2, h.1⟩),
        ite_eq_right (fun h => h1 ⟨h.2, h.1⟩)]; omega

/-- Рождение картановской диагонали `sl(W_n)`: `[S_{u,v}, A_{u,v}]_{u, u} = -2` (вне `so(W_n)`). -/
theorem comm_elemSym_elemSkew_diag {n : Nat} (u v : WorkIdx n) (huv : u ≠ v) :
    matComm (elemSym u v) (elemSkew u v) u u = -2 := by
  have hSA : matMul (elemSym u v) (elemSkew u v) u u = -1 := by
    dsimp [matMul]
    rw [foldl_single_idx (workDim n) (fun k => elemSym u v u k * elemSkew u v k u) v.val
      (fun k hkv => by
        have hne : k ≠ v := fun h => hkv (congrArg Fin.val h)
        dsimp [elemSym]; rw [ite_eq_right (fun h => hne h.2), ite_eq_right (fun h => huv h.1)]; simp)]
    rw [dite_eq_left v.isLt]; dsimp [elemSym, elemSkew]
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h => huv h.1),
        ite_eq_right (fun h => huv h.2), ite_eq_left ⟨rfl, rfl⟩]; decide
  have hAS : matMul (elemSkew u v) (elemSym u v) u u = 1 := by
    dsimp [matMul]
    rw [foldl_single_idx (workDim n) (fun k => elemSkew u v u k * elemSym u v k u) v.val
      (fun k hkv => by
        have hne : k ≠ v := fun h => hkv (congrArg Fin.val h)
        dsimp [elemSkew]; rw [ite_eq_right (fun h => hne h.2), ite_eq_right (fun h => huv h.1)]; simp)]
    rw [dite_eq_left v.isLt]; dsimp [elemSkew, elemSym]
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h => huv h.1),
        ite_eq_right (fun h => huv h.2), ite_eq_left ⟨rfl, rfl⟩]; decide
  dsimp [matComm]; rw [hSA, hAS]; decide

-- === [BLOCK 2 START: Распространение дефекта итерированными скобками] ===

/-- Теорема распространения симметрийного дефекта итерированными скобками `[X, C₁]` на `W_n`:
    если мономиальный оператор `X` переносит носитель дефекта `±2` матрицы `C₁`
    в непокрытую транспонированную позицию, коммутатор `[X, C₁]` также не кососимметричен. -/
theorem monomial_shift_escapes_so {n : Nat}
    (X C₁ : WorkMat n) (u i i' i'' j j' : WorkIdx n)
    (hXui : X u i = 1 ∨ X u i = -1)
    (hCij : C₁ i j = 2 ∨ C₁ i j = -2)
    (hX_row_u : ∀ k : WorkIdx n, k ≠ i → X u k = 0)
    (hX_col_j : ∀ k : WorkIdx n, k ≠ i' → X k j = 0)
    (hX_row_j : ∀ k : WorkIdx n, k ≠ j' → X j k = 0)
    (hX_col_u : ∀ k : WorkIdx n, k ≠ i'' → X k u = 0)
    (hC_ui' : C₁ u i' = 0)
    (hC_j'u : C₁ j' u = 0)
    (hC_ji'' : C₁ j i'' = 0) :
    ¬ IsSkewMat (matComm X C₁) := by
  have hXC_uj : matMul X C₁ u j = X u i * C₁ i j := by
    dsimp [matMul]
    rw [foldl_single_idx (workDim n) (fun k => X u k * C₁ k j) i.val
      (fun k hk => by rw [hX_row_u k (fun h => hk (congrArg Fin.val h))]; simp),
      dite_eq_left i.isLt]
  have hCX_uj : matMul C₁ X u j = C₁ u i' * X i' j := by
    dsimp [matMul]
    rw [foldl_single_idx (workDim n) (fun k => C₁ u k * X k j) i'.val
      (fun k hk => by rw [hX_col_j k (fun h => hk (congrArg Fin.val h))]; simp),
      dite_eq_left i'.isLt]
  have hXC_ju : matMul X C₁ j u = X j j' * C₁ j' u := by
    dsimp [matMul]
    rw [foldl_single_idx (workDim n) (fun k => X j k * C₁ k u) j'.val
      (fun k hk => by rw [hX_row_j k (fun h => hk (congrArg Fin.val h))]; simp),
      dite_eq_left j'.isLt]
  have hCX_ju : matMul C₁ X j u = C₁ j i'' * X i'' u := by
    dsimp [matMul]
    rw [foldl_single_idx (workDim n) (fun k => C₁ j k * X k u) i''.val
      (fun k hk => by rw [hX_col_u k (fun h => hk (congrArg Fin.val h))]; simp),
      dite_eq_left i''.isLt]
  intro hSkew
  have hsym := hSkew u j
  dsimp [matComm] at hsym
  rw [hXC_uj, hCX_uj, hXC_ju, hCX_ju, hC_ui', hC_j'u, hC_ji''] at hsym
  rcases hXui with h1 | hm1 <;> rcases hCij with h2 | hm2
  · simp [h1, h2] at hsym
  · simp [h1, hm2] at hsym
  · simp [hm1, h2] at hsym
  · simp [hm1, hm2] at hsym

-- === [BLOCK 2 END] ===

-- === [BLOCK 3 START: Алгебраическая двойственность и S_{u,v} * A_{u,v}] ===

/-- Транспонирование произведения кососимметрической и симметрической матриц:
    если `Aᵀ = -A` и `Sᵀ = S`, то `(A * S)_{x, y} = -(S * A)_{y, x}`. -/
theorem matMul_skew_sym_entry {n : Nat} {A S : WorkMat n}
    (hA : IsSkewMat A) (hS : IsSymMat S) (x y : WorkIdx n) :
    matMul A S x y = - matMul S A y x := by
  dsimp [matMul]
  have gen : ∀ (lim : Nat) (hlim : lim ≤ workDim n),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A x ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlim⟩ *
              S ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlim⟩ y) 0 =
      - Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + S y ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlim⟩ *
              A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlim⟩ x) 0 := by
    intro lim
    induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hlim
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hterm : A x ⟨d, hlim⟩ * S ⟨d, hlim⟩ y = -(S y ⟨d, hlim⟩ * A ⟨d, hlim⟩ x) := by
        rw [hA ⟨d, hlim⟩ x, hS ⟨d, hlim⟩ y, Int.neg_mul, Int.mul_comm]
      rw [ih (Nat.le_of_succ_le hlim), hterm]
      omega
  exact gen (workDim n) (Nat.le_refl _)

/-- Произведение `S_{u,v} * A_{u,v} = E_{v,v} - E_{u,u}` по всем координатам `(x, y)`. -/
theorem mul_elemSym_elemSkew_full {n : Nat}
    (u v : WorkIdx n) (huv : u ≠ v) (x y : WorkIdx n) :
    matMul (elemSym u v) (elemSkew u v) x y =
      (if x = v ∧ y = v then 1 else 0) - (if x = u ∧ y = u then 1 else 0) := by
  dsimp [matMul]
  by_cases hxu : x = u
  · rw [foldl_single_idx (workDim n) (fun k => elemSym u v x k * elemSkew u v k y) v.val
      (fun k hkv => by
        have hne : k ≠ v := fun h => hkv (congrArg Fin.val h)
        dsimp [elemSym]; simp [hxu, hne, huv]),
      dite_eq_left v.isLt]
    dsimp [elemSym, elemSkew]
    by_cases hyu : y = u
    · simp [hxu, hyu, huv]
    · simp [hxu, hyu, huv, huv.symm]
  · by_cases hxv : x = v
    · rw [foldl_single_idx (workDim n) (fun k => elemSym u v x k * elemSkew u v k y) u.val
        (fun k hku => by
          have hne : k ≠ u := fun h => hku (congrArg Fin.val h)
          dsimp [elemSym]; simp [hxv, hne, huv.symm]),
        dite_eq_left u.isLt]
      dsimp [elemSym, elemSkew]
      by_cases hyv : y = v
      · simp [hxv, hyv, huv.symm]
      · simp [hxv, hyv, huv, huv.symm]
    · rw [foldl_all_zero (workDim n) _ (fun k => by
        dsimp [elemSym]; simp [hxu, hxv])]
      simp [hxu, hxv]

-- === [BLOCK 3 END] ===

-- === [BLOCK 4 START: Полный каскад so(W_n) → sl(W_n) → gl(W_n) и полный след] ===

/-- Полный матричный след `Tr(M) = ∑_{k} M_{k, k}` на `W_n`. -/
def matTrace {n : Nat} (M : WorkMat n) : Int :=
  Fin.foldl (workDim n) (fun acc k => acc + M k k) 0

/-- Полная картановская диагональ `[S_{u,v}, A_{u,v}] = 2(E_{v,v} - E_{u,u})` по всем `(x, y)`. -/
theorem comm_elemSym_elemSkew_full {n : Nat}
    (u v : WorkIdx n) (huv : u ≠ v) (x y : WorkIdx n) :
    matComm (elemSym u v) (elemSkew u v) x y =
      (if x = v ∧ y = v then 2 else 0) - (if x = u ∧ y = u then 2 else 0) := by
  dsimp [matComm]
  rw [matMul_skew_sym_entry (elemSkew_isSkewMat u v) (elemSym_isSymMat u v) x y,
      mul_elemSym_elemSkew_full u v huv x y,
      mul_elemSym_elemSkew_full u v huv y x]
  by_cases h1 : x = v ∧ y = v
  · simp [h1, huv.symm]
  · by_cases h2 : x = u ∧ y = u
    · simp [h2, huv]
    · have h1' : ¬ (y = v ∧ x = v) := fun h => h1 ⟨h.2, h.1⟩
      have h2' : ¬ (y = u ∧ x = u) := fun h => h2 ⟨h.2, h.1⟩
      simp [h1, h2, h1', h2']

/-- Квадрат `S_{u,v} * S_{u,v} = E_{u,u} + E_{v,v}` по всем координатам `(x, y)`. -/
theorem elemSym_sq_full {n : Nat}
    (u v : WorkIdx n) (huv : u ≠ v) (x y : WorkIdx n) :
    matMul (elemSym u v) (elemSym u v) x y =
      (if x = u ∧ y = u then 1 else 0) + (if x = v ∧ y = v then 1 else 0) := by
  dsimp [matMul]
  by_cases hxu : x = u
  · rw [foldl_single_idx (workDim n) (fun k => elemSym u v x k * elemSym u v k y) v.val
      (fun k hkv => by
        have hne : k ≠ v := fun h => hkv (congrArg Fin.val h)
        dsimp [elemSym]; simp [hxu, hne, huv]),
      dite_eq_left v.isLt]
    dsimp [elemSym]
    by_cases hyu : y = u
    · simp [hxu, hyu, huv]
    · simp [hxu, hyu, huv, huv.symm]
  · by_cases hxv : x = v
    · rw [foldl_single_idx (workDim n) (fun k => elemSym u v x k * elemSym u v k y) u.val
        (fun k hku => by
          have hne : k ≠ u := fun h => hku (congrArg Fin.val h)
          dsimp [elemSym]; simp [hxv, hne, huv.symm]),
        dite_eq_left u.isLt]
      dsimp [elemSym]
      by_cases hyv : y = v
      · simp [hxv, hyv, huv.symm]
      · simp [hxv, hyv, huv, huv.symm]
    · rw [foldl_all_zero (workDim n) _ (fun k => by
        dsimp [elemSym]; simp [hxu, hxv])]
      simp [hxu, hxv]

/-- Полный след квадрата `Tr(S_{u,v}²) = 2 ≠ 0` по всему пространству `W_n` (выход из `sl` в `gl`). -/
theorem matTrace_elemSym_sq {n : Nat} (u v : WorkIdx n) (huv : u ≠ v) :
    matTrace (matMul (elemSym u v) (elemSym u v)) = 2 := by
  dsimp [matTrace]
  have huv_val : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have gen : ∀ (lim : Nat) (hlim : lim ≤ workDim n),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + matMul (elemSym u v) (elemSym u v)
          ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlim⟩
          ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlim⟩) 0 =
      (if u.val < lim then 1 else 0) + (if v.val < lim then 1 else 0) := by
    intro lim
    induction lim with
    | zero => intro _; simp [Fin.foldl]
    | succ d ih =>
      intro hlim
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hlim), elemSym_sq_full u v huv]
      by_cases hdu : d = u.val
      · have hu_eq : (⟨d, hlim⟩ : WorkIdx n) = u := Fin.ext hdu
        simp [hu_eq, huv]; omega
      · by_cases hdv : d = v.val
        · have hv_eq : (⟨d, hlim⟩ : WorkIdx n) = v := Fin.ext hdv
          simp [hv_eq, huv.symm]; omega
        · have hu_ne : (⟨d, hlim⟩ : WorkIdx n) ≠ u := fun h => hdu (congrArg Fin.val h)
          have hv_ne : (⟨d, hlim⟩ : WorkIdx n) ≠ v := fun h => hdv (congrArg Fin.val h)
          simp [hu_ne, hv_ne]; omega
  rw [gen (workDim n) (Nat.le_refl _), ite_eq_left u.isLt, ite_eq_left v.isLt]
  decide

/-- Итоговый сертификат полного каскада `so(W_n) → sl(W_n) → gl(W_n)` при `n ≥ 4`. -/
theorem rank_jump_cascade_law (n : Nat) (hn : 4 ≤ n) (s : SignGauge n) (hs : IsValidGauge s)
    (u v : WorkIdx n) (huv : u ≠ v) :
    ¬ IsSkewMat (matComm
      (compressedL (applyGauge s (cubicCochain n)) (axis0 hn))
      (compressedR (applyGauge s (cubicCochain n)) (axis2 hn))) ∧
    matComm (elemSym u v) (elemSkew u v) u u = -2 ∧
    matTrace (matMul (elemSym u v) (elemSym u v)) ≠ 0 := by
  refine ⟨cubic_twist_escapes_so_for_all_n_ge_4 n hn s hs,
          comm_elemSym_elemSkew_diag u v huv, ?_⟩
  rw [matTrace_elemSym_sq u v huv]
  decide

-- === [BLOCK 4 END] ===

-- === [BLOCK 5 START: Замкнутость скобки Ли в so(W_n) и бесследовость] ===

/-- Транспонирование матричного произведения: `(A * B)ᵀ_{i, j} = (Bᵀ * Aᵀ)_{i, j}`. -/
theorem matMul_transpose_entry {n : Nat} (A B : WorkMat n) (i j : WorkIdx n) :
    matMul A B j i = matMul (fun x y => B y x) (fun x y => A y x) i j := by
  dsimp [matMul]
  have gen : ∀ (lim : Nat) (hlim : lim ≤ workDim n),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A j ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlim⟩ *
              B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlim⟩ i) 0 =
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlim⟩ i *
              A j ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlim⟩) 0 := by
    intro lim
    induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hlim
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hlim), Int.mul_comm]
  exact gen (workDim n) (Nat.le_refl _)

private theorem matMul_skew_transpose_eq {n : Nat} {P Q : WorkMat n}
    (hP : IsSkewMat P) (hQ : IsSkewMat Q) (i j : WorkIdx n) :
    matMul (fun x y => P y x) (fun x y => Q y x) i j = matMul P Q i j := by
  dsimp [matMul]
  have gen : ∀ (lim : Nat) (hlim : lim ≤ workDim n),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + P ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlim⟩ i *
              Q j ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlim⟩) 0 =
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + P i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlim⟩ *
              Q ⟨k.val, Nat.lt_of_lt_of_le k.isLt hlim⟩ j) 0 := by
    intro lim
    induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hlim
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      have ht : P ⟨d, hlim⟩ i * Q j ⟨d, hlim⟩ = P i ⟨d, hlim⟩ * Q ⟨d, hlim⟩ j := by
        rw [hP i ⟨d, hlim⟩, hQ ⟨d, hlim⟩ j, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [ih (Nat.le_of_succ_le hlim), ht]
  exact gen (workDim n) (Nat.le_refl _)

/-- Замкнутость алгебры Ли `so(W_n)`: коммутатор двух кососимметрических матриц кососимметричен. -/
theorem isSkewMat_matComm {n : Nat} {A B : WorkMat n}
    (hA : IsSkewMat A) (hB : IsSkewMat B) :
    IsSkewMat (matComm A B) := by
  intro i j
  dsimp [matComm]
  rw [matMul_transpose_entry A B i j, matMul_transpose_entry B A i j,
      matMul_skew_transpose_eq hB hA i j, matMul_skew_transpose_eq hA hB i j]
  omega

/-- Любая кососимметрическая матрица в `so(W_n)` имеет нулевой след (`Tr(A) = 0`). -/
theorem matTrace_eq_zero_of_isSkewMat {n : Nat} {A : WorkMat n} (hA : IsSkewMat A) :
    matTrace A = 0 := by
  dsimp [matTrace]
  apply foldl_all_zero
  intro k
  have hk := hA k k
  omega

-- === [BLOCK 5 END] ===

-- === [BLOCK 6a START: Двухточечный проектор и правое умножение] ===

/-- Удвоенная симметрическая часть `S(M) = M + Mᵀ` (проекция выхода из `so`). -/
def symPart {ι : Type} (M : ι → ι → Int) (i j : ι) : Int :=
  M i j + M j i

/-- Двухточечный проектор на подпространство `⟨e_u, e_v⟩` (`P_{u,v} = E_{u,u} + E_{v,v}`). -/
def projTwo {n : Nat} (u v : WorkIdx n) : WorkMat n :=
  fun i j => (if i = u ∧ j = u then 1 else 0) + (if i = v ∧ j = v then 1 else 0)

/-- Симметричность двухточечного проектора `P_{u,v}ᵀ = P_{u,v}`. -/
theorem projTwo_isSymMat {n : Nat} (u v : WorkIdx n) : IsSymMat (projTwo u v) := by
  intro i j; dsimp [projTwo]; simp only [and_comm]

/-- Универсальное правое умножение `A * projTwo u v` для произвольной матрицы `A : WorkMat n`. -/
theorem matMul_projTwo_right {n : Nat} (A : WorkMat n)
    (u v : WorkIdx n) (huv : u ≠ v) (a b : WorkIdx n) :
    matMul A (projTwo u v) a b =
      (if b = u then A a u else 0) + (if b = v then A a v else 0) := by
  dsimp [matMul]
  by_cases hbu : b = u
  · rw [foldl_single_idx (workDim n) (fun k => A a k * projTwo u v k b) u.val
      (fun k hku => by
        have hne : k ≠ u := fun h => hku (congrArg Fin.val h)
        dsimp [projTwo]; simp [hbu, hne, huv]),
      dite_eq_left u.isLt]
    dsimp [projTwo]; simp [hbu, huv]
  · by_cases hbv : b = v
    · rw [foldl_single_idx (workDim n) (fun k => A a k * projTwo u v k b) v.val
        (fun k hkv => by
          have hne : k ≠ v := fun h => hkv (congrArg Fin.val h)
          dsimp [projTwo]; simp [hbv, hne, huv.symm]),
        dite_eq_left v.isLt]
      dsimp [projTwo]; simp [hbv, huv.symm]
    · rw [foldl_all_zero (workDim n) _ (fun k => by
        dsimp [projTwo]; simp [hbu, hbv])]
      simp [hbu, hbv]

-- === [BLOCK 6a END] ===
-- === [BLOCK 6b START: Трёхсторонняя двойственность, плоский 2×2-блок и симметрия] ===

/-- Общий принцип двойственности для любой симметрической матрицы `P` (`Pᵀ = P`):
    левое умножение `P * B` совпадает с транспонированным правым умножением `(Bᵀ * P)ᵀ`. -/
theorem matMul_sym_left_eq_right {n : Nat} {P : WorkMat n} (hP : IsSymMat P)
    (B : WorkMat n) (x y : WorkIdx n) :
    matMul P B x y = matMul (fun a b => B b a) P y x := by
  have hsym : (fun a b => P b a) = P := by
    funext a b; exact hP a b
  rw [matMul_transpose_entry P B y x, hsym]

/-- Левое умножение `projTwo u v * B` как следствие правого умножения (`matMul_projTwo_right`). -/
theorem matMul_projTwo_left {n : Nat} (B : WorkMat n)
    (u v : WorkIdx n) (huv : u ≠ v) (x y : WorkIdx n) :
    matMul (projTwo u v) B x y =
      (if x = u then B u y else 0) + (if x = v then B v y else 0) := by
  rw [matMul_sym_left_eq_right (projTwo_isSymMat u v) B x y,
      matMul_projTwo_right (fun a b => B b a) u v huv y x]

/-- Третья сторона — канонический 2×2-блок `P_{u,v} * B * P_{u,v}` в плоской форме по `(x, y)`. -/
theorem matMul_projTwo_sandwich {n : Nat} (B : WorkMat n)
    (u v : WorkIdx n) (huv : u ≠ v) (x y : WorkIdx n) :
    matMul (projTwo u v) (matMul B (projTwo u v)) x y =
      (if x = u ∧ y = u then B u u else 0) +
      (if x = u ∧ y = v then B u v else 0) +
      (if x = v ∧ y = u then B v u else 0) +
      (if x = v ∧ y = v then B v v else 0) := by
  rw [matMul_projTwo_left (matMul B (projTwo u v)) u v huv x y,
      matMul_projTwo_right B u v huv u y,
      matMul_projTwo_right B u v huv v y]
  by_cases hxu : x = u
  · by_cases hyu : y = u
    · simp [hxu, hyu, huv]
    · by_cases hyv : y = v
      · simp [hxu, hyv, huv, huv.symm]
      · simp [hxu, hyu, hyv, huv]
  · by_cases hxv : x = v
    · by_cases hyu : y = u
      · simp [hxv, hyu, huv, huv.symm]
      · by_cases hyv : y = v
        · simp [hxv, hyv, huv.symm]
        · simp [hxv, hyu, hyv, huv.symm]
    · simp [hxu, hxv]

/-- Сохранение симметричности при двустороннем сжатии `P_{u,v} * B * P_{u,v}`. -/
theorem matMul_projTwo_sandwich_isSymMat {n : Nat} {B : WorkMat n}
    (hB : IsSymMat B) (u v : WorkIdx n) (huv : u ≠ v) :
    IsSymMat (fun x y => matMul (projTwo u v) (matMul B (projTwo u v)) x y) := by
  intro x y; dsimp
  rw [matMul_projTwo_sandwich B u v huv y x, matMul_projTwo_sandwich B u v huv x y, hB u v]
  simp only [and_comm]
  rw [Int.add_right_comm (if x = u ∧ y = u then B u u else 0)]

/-- Сохранение кососимметричности при двустороннем сжатии `P_{u,v} * B * P_{u,v}`. -/
theorem matMul_projTwo_sandwich_isSkewMat {n : Nat} {B : WorkMat n}
    (hB : IsSkewMat B) (u v : WorkIdx n) (huv : u ≠ v) :
    IsSkewMat (fun x y => matMul (projTwo u v) (matMul B (projTwo u v)) x y) := by
  have huu : B u u = 0 := by have h := hB u u; omega
  have hvv : B v v = 0 := by have h := hB v v; omega
  intro x y; dsimp
  rw [matMul_projTwo_sandwich B u v huv y x, matMul_projTwo_sandwich B u v huv x y,
      huu, hvv, hB u v]
  simp only [and_comm]
  by_cases h1 : x = u ∧ y = v
  · simp [h1, huv.symm]
  · by_cases h2 : x = v ∧ y = u
    · simp [h2, huv, huv.symm]
    · simp [h1, h2]

/-- Проективность оператора сжатия: `P_{u,v}(P_{u,v}(B)) = P_{u,v}(B)` для любой матрицы `B`. -/
theorem matMul_projTwo_sandwich_idem {n : Nat} (B : WorkMat n)
    (u v : WorkIdx n) (huv : u ≠ v) (x y : WorkIdx n) :
    let PB : WorkMat n := fun a b => matMul (projTwo u v) (matMul B (projTwo u v)) a b
    matMul (projTwo u v) (matMul PB (projTwo u v)) x y = PB x y := by
  intro PB
  rw [matMul_projTwo_sandwich PB u v huv x y]
  dsimp [PB]
  rw [matMul_projTwo_sandwich B u v huv u u, matMul_projTwo_sandwich B u v huv u v,
      matMul_projTwo_sandwich B u v huv v u, matMul_projTwo_sandwich B u v huv v v,
      matMul_projTwo_sandwich B u v huv x y]
  simp [huv, huv.symm]

/-- Идемпотентность двухточечного проектора `P_{u,v} * P_{u,v} = P_{u,v}` (`u ≠ v`). -/
theorem projTwo_idempotent {n : Nat} (u v : WorkIdx n) (huv : u ≠ v) (x y : WorkIdx n) :
    matMul (projTwo u v) (projTwo u v) x y = projTwo u v x y := by
  rw [matMul_projTwo_right (projTwo u v) u v huv x y]
  dsimp [projTwo]
  by_cases hyu : y = u
  · simp [hyu, huv]
  · by_cases hyv : y = v
    · simp [hyv, huv.symm]
    · simp [hyu, hyv]

-- === [BLOCK 6b END] ===

-- === [BLOCK 7 START: Финальный мост cubicCochain → S_{5,2} → sl → gl] ===

/-- Сжатие симметрической части `symPart M` проектором `P_{u,v}` на пару `{u, v}` (`u ≠ v`):
    при нулевой диагонали на `{u, v}` и дефекте `M u v = 2 * eps`, `M v u = 0`
    проекция `P_{u,v} * (symPart M) * P_{u,v}` точно равна `(2 * eps) • S_{u,v}`. -/
theorem symPart_two_point_projection {n : Nat} (M : WorkMat n)
    (u v : WorkIdx n) (huv : u ≠ v) (eps : Int)
    (huu_val : M u u = 0) (hvv_val : M v v = 0)
    (huv_val : M u v = 2 * eps) (hvu_val : M v u = 0) (x y : WorkIdx n) :
    matMul (projTwo u v) (matMul (symPart M) (projTwo u v)) x y =
      (2 * eps) * elemSym u v x y := by
  rw [matMul_projTwo_sandwich (symPart M) u v huv x y]
  dsimp [symPart, elemSym]
  rw [huu_val, hvv_val, huv_val, hvu_val]
  by_cases h1 : x = u ∧ y = v
  · simp [h1, huv]
  · by_cases h2 : x = v ∧ y = u
    · simp [h2, huv.symm]
    · simp [h1, h2]

private theorem two_pow_inj : ∀ {a b : Nat}, 2 ^ a = 2 ^ b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => by
    have h1 : 2 ^ (b + 1) ≥ 2 := Nat.le_mul_of_pos_left 2 (Nat.two_pow_pos b)
    omega
  | a + 1, 0, h => by
    have h1 : 2 ^ (a + 1) ≥ 2 := Nat.le_mul_of_pos_left 2 (Nat.two_pow_pos a)
    omega
  | a + 1, b + 1, h => by
    have h' : 2 ^ a = 2 ^ b := by
      have hm : 2 ^ a * 2 = 2 ^ b * 2 := h
      omega
    exact congrArg Nat.succ (two_pow_inj h')

/-- Нулевая диагональ любого сжатого коммутатора `[L_a^{(F)}, R_b^{(F)}]_{w, w} = 0` при `a ≠ b`. -/
theorem matComm_LR_diag_zero {n : Nat} (F : SignCochain n)
    (a b : Fin n) (hab : a ≠ b) (w : WorkIdx n) :
    matComm (compressedL F a) (compressedR F b) w w = 0 := by
  rw [matComm_LR_entry, ite_eq_right]
  intro heq
  have hval := congrArg Fin.val heq
  dsimp [xorIdx, genIdx, embedWork] at hval
  have h1 : ((2 ^ a.val ^^^ (w.val + 1)) ^^^ 2 ^ b.val) ^^^ (w.val + 1) =
      (w.val + 1) ^^^ (w.val + 1) := congrArg (· ^^^ (w.val + 1)) hval
  rw [Nat.xor_self] at h1
  have hab_pow : 2 ^ a.val = 2 ^ b.val := by
    have hassoc : (2 ^ a.val ^^^ (w.val + 1)) ^^^ 2 ^ b.val =
        (2 ^ a.val ^^^ 2 ^ b.val) ^^^ (w.val + 1) := by
      rw [Nat.xor_assoc, Nat.xor_comm (w.val + 1) (2 ^ b.val), ← Nat.xor_assoc]
    rw [hassoc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h1
    have h2 : (2 ^ a.val ^^^ 2 ^ b.val) ^^^ 2 ^ b.val = 0 ^^^ 2 ^ b.val :=
      congrArg (· ^^^ 2 ^ b.val) h1
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h2
    exact h2
  exact hab (Fin.ext (two_pow_inj hab_pow))

private theorem two_pow_ge_16_aux : ∀ (n : Nat), 4 ≤ n → 16 ≤ 2 ^ n
  | 4, _ => by decide
  | n + 1, hn => by
    have h4 : 4 ≤ n := by omega
    exact Nat.le_trans (two_pow_ge_16_aux n h4) (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))

/-- **Финальный мост каскада:** для любого `n ≥ 4` и произвольной калибровки `s`
    двухточечная симметрическая проекция кубического твиста `C₁^(s)` на паре `{5, 2}`
    точно порождает элементарный генератор `(2 * eps) • S_{5,2}` с `eps ∈ {±1}`. -/
theorem cubic_twist_two_point_generates_elemSym (n : Nat) (hn : 4 ≤ n)
    (s : SignGauge n) (hs : IsValidGauge s) :
    ∃ (u v : WorkIdx n) (eps : Int),
      u ≠ v ∧ (eps = 1 ∨ eps = -1) ∧
      ∀ x y : WorkIdx n,
        matMul (projTwo u v)
          (matMul (symPart (matComm
            (compressedL (applyGauge s (cubicCochain n)) (axis0 hn))
            (compressedR (applyGauge s (cubicCochain n)) (axis2 hn))))
          (projTwo u v)) x y = (2 * eps) * elemSym u v x y := by
  have hpow : 16 ≤ 2 ^ n := two_pow_ge_16_aux n hn
  let v : WorkIdx n := ⟨2, by dsimp [workDim]; omega⟩
  let u : WorkIdx n := ⟨5, by dsimp [workDim]; omega⟩
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [u, v] at this; omega
  have hax : axis0 hn ≠ axis2 hn := by
    intro h; have := congrArg Fin.val h; dsimp [axis0, axis2] at this; omega
  let C1 := matComm
    (compressedL (applyGauge s (cubicCochain n)) (axis0 hn))
    (compressedR (applyGauge s (cubicCochain n)) (axis2 hn))
  have hC_uv : C1 u v = 2 ∨ C1 u v = -2 := by
    dsimp [C1]
    rw [matComm_LR_applyGauge s hs (cubicCochain n) (axis0 hn) (axis2 hn) u v]
    have hbase : matComm (compressedL (cubicCochain n) (axis0 hn))
        (compressedR (cubicCochain n) (axis2 hn)) u v = -2 := by
      rw [matComm_LR_entry]
      have h1 : xorIdx (xorIdx (genIdx (axis0 hn)) (embedWork v)) (genIdx (axis2 hn)) = embedWork u := by
        apply Fin.ext; dsimp [xorIdx, genIdx, embedWork, axis0, axis2, u, v]
      have h2 : inWorkMask (xorIdx (embedWork v) (genIdx (axis2 hn))) = true := by
        have hv : (xorIdx (embedWork v) (genIdx (axis2 hn))).val = 7 := by
          dsimp [xorIdx, genIdx, embedWork, axis2, v]
        dsimp [inWorkMask]; rw [hv]; simp only [decide_eq_true_eq]; omega
      have h3 : inWorkMask (xorIdx (genIdx (axis0 hn)) (embedWork v)) = true := by
        have hv : (xorIdx (genIdx (axis0 hn)) (embedWork v)).val = 2 := by
          dsimp [xorIdx, genIdx, embedWork, axis0, v]
        dsimp [inWorkMask]; rw [hv]; simp only [decide_eq_true_eq]; omega
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
      unfold cubicCochain
      have hx1 : (genIdx (axis0 hn)).val = 1 := rfl
      have hx2 : (xorIdx (embedWork v) (genIdx (axis2 hn))).val = 7 := by
        dsimp [xorIdx, genIdx, embedWork, axis2, v]
      have hx3 : (embedWork v).val = 3 := rfl
      have hx4 : (genIdx (axis2 hn)).val = 4 := rfl
      have hx5 : (xorIdx (genIdx (axis0 hn)) (embedWork v)).val = 2 := by
        dsimp [xorIdx, genIdx, embedWork, axis0, v]
      rw [hx1, hx2, hx3, hx4, hx5]; decide
    rw [hbase]
    rcases hs.1 (genIdx (axis0 hn)) with ha | ha <;> rcases hs.1 (genIdx (axis2 hn)) with hb | hb <;>
    rcases hs.1 (embedWork u) with hu | hu <;> rcases hs.1 (embedWork v) with hv | hv <;>
    simp [ha, hb, hu, hv]
  have hC_vu : C1 v u = 0 := by
    dsimp [C1]
    rw [matComm_LR_applyGauge s hs (cubicCochain n) (axis0 hn) (axis2 hn) v u]
    have hbase : matComm (compressedL (cubicCochain n) (axis0 hn))
        (compressedR (cubicCochain n) (axis2 hn)) v u = 0 := by
      rw [matComm_LR_entry]
      have h1 : xorIdx (xorIdx (genIdx (axis0 hn)) (embedWork u)) (genIdx (axis2 hn)) = embedWork v := by
        apply Fin.ext; dsimp [xorIdx, genIdx, embedWork, axis0, axis2, u, v]
      have h2 : inWorkMask (xorIdx (embedWork u) (genIdx (axis2 hn))) = true := by
        have hv : (xorIdx (embedWork u) (genIdx (axis2 hn))).val = 2 := by
          dsimp [xorIdx, genIdx, embedWork, axis2, u]
        dsimp [inWorkMask]; rw [hv]; simp only [decide_eq_true_eq]; omega
      have h3 : inWorkMask (xorIdx (genIdx (axis0 hn)) (embedWork u)) = true := by
        have hv : (xorIdx (genIdx (axis0 hn)) (embedWork u)).val = 7 := by
          dsimp [xorIdx, genIdx, embedWork, axis0, u]
        dsimp [inWorkMask]; rw [hv]; simp only [decide_eq_true_eq]; omega
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3]
      unfold cubicCochain
      have hx1 : (genIdx (axis0 hn)).val = 1 := rfl
      have hx2 : (xorIdx (embedWork u) (genIdx (axis2 hn))).val = 2 := by
        dsimp [xorIdx, genIdx, embedWork, axis2, u]
      have hx3 : (embedWork u).val = 6 := rfl
      have hx4 : (genIdx (axis2 hn)).val = 4 := rfl
      have hx5 : (xorIdx (genIdx (axis0 hn)) (embedWork u)).val = 7 := by
        dsimp [xorIdx, genIdx, embedWork, axis0, u]
      rw [hx1, hx2, hx3, hx4, hx5]; decide
    rw [hbase, Int.mul_zero]
  rcases hC_uv with hpos | hneg
  · refine ⟨u, v, 1, huv, Or.inl rfl, fun x y => ?_⟩
    exact symPart_two_point_projection C1 u v huv 1
      (matComm_LR_diag_zero _ _ _ hax u) (matComm_LR_diag_zero _ _ _ hax v)
      (by omega) hC_vu x y
  · refine ⟨u, v, -1, huv, Or.inr rfl, fun x y => ?_⟩
    exact symPart_two_point_projection C1 u v huv (-1)
      (matComm_LR_diag_zero _ _ _ hax u) (matComm_LR_diag_zero _ _ _ hax v)
      (by omega) hC_vu x y

-- === [BLOCK 7 END] ===

end CliffordOdd.RankJump
