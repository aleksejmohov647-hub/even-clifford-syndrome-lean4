/-!
# SlGeneration: Автономный модуль порождения полного базиса `sl(W_n)` на чистом `Init`
-/

namespace CliffordOdd.SlGeneration

abbrev Mat (m : Nat) := Fin m → Fin m → Int

def matAdd {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j + B i j
def matSub {m : Nat} (A B : Mat m) : Mat m := fun i j => A i j - B i j
def matSmul {m : Nat} (c : Int) (A : Mat m) : Mat m := fun i j => c * A i j
def matTrans {m : Nat} (A : Mat m) : Mat m := fun i j => A j i

def matMul {m : Nat} (A B : Mat m) : Mat m :=
  fun i j => Fin.foldl m (fun acc k => acc + A i k * B k j) 0

def matComm {m : Nat} (A B : Mat m) : Mat m :=
  matSub (matMul A B) (matMul B A)

/-- Элементарная матричная единица `E_{u,v}`. -/
def elemE {m : Nat} (u v : Fin m) : Mat m :=
  fun i j => if i = u ∧ j = v then 1 else 0

/-- Элементарная симметрическая матрица `S_{u,v} = E_{u,v} + E_{v,u}`. -/
def elemSym {m : Nat} (u v : Fin m) : Mat m :=
  matAdd (elemE u v) (elemE v u)

/-- Элементарная кососимметрическая матрица `A_{u,v} = E_{u,v} - E_{v,u}` (`∈ so(m)`). -/
def elemSkew {m : Nat} (u v : Fin m) : Mat m :=
  matSub (elemE u v) (elemE v u)

/-- Картановская диагональ `H_{u,v} = E_{u,u} - E_{v,v}` (`∈ sl(m)`). -/
def elemCartan {m : Nat} (u v : Fin m) : Mat m :=
  matSub (elemE u u) (elemE v v)

/-! ### Базовые свёртки и билинейность `matMul` на чистом `Init` -/

theorem foldl_zero (m : Nat) (f : Fin m → Int) (hz : ∀ k : Fin m, f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 = 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), hz ⟨d, hl⟩, Int.zero_add]
  exact gen m (Nat.le_refl m)

theorem foldl_single (m : Nat) (f : Fin m → Int) (k₀ : Fin m)
    (hz : ∀ k : Fin m, k ≠ k₀ → f k = 0) :
    Fin.foldl m (fun acc k => acc + f k) 0 = f k₀ := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 =
      if h : k₀.val < lim then f k₀ else 0 := by
    intro lim; induction lim with
    | zero => intro _; rw [dite_eq_right (Nat.not_lt_zero k₀.val)]; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last]; dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]
      by_cases hlast : d = k₀.val
      · have hk : (⟨d, hl⟩ : Fin m) = k₀ := Fin.ext hlast
        have hlt1 : ¬ (k₀.val < d) := by rw [← hlast]; exact Nat.lt_irrefl d
        have hlt2 : k₀.val < d + 1 := by rw [← hlast]; exact Nat.lt_succ_self d
        rw [dite_eq_right hlt1, dite_eq_left hlt2, Int.zero_add, hk]
      · have hne : (⟨d, hl⟩ : Fin m) ≠ k₀ := fun h => hlast (congrArg Fin.val h)
        rw [hz ⟨d, hl⟩ hne, Int.add_zero]
        by_cases hp : k₀.val < d
        · rw [dite_eq_left hp, dite_eq_left (Nat.lt_succ_of_lt hp)]
        · rw [dite_eq_right hp, dite_eq_right (by omega : ¬ (k₀.val < d + 1))]
  have hres := gen m (Nat.le_refl m)
  rw [dite_eq_left k₀.isLt] at hres
  exact hres

theorem foldl_add (m : Nat) (f g : Fin m → Int) :
    Fin.foldl m (fun acc k => acc + (f k + g k)) 0 =
      Fin.foldl m (fun acc k => acc + f k) 0 + Fin.foldl m (fun acc k => acc + g k) 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩)) 0 =
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 +
      Fin.foldl lim (fun acc (k : Fin lim) => acc + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]; omega
  exact gen m (Nat.le_refl m)

theorem foldl_sub (m : Nat) (f g : Fin m → Int) :
    Fin.foldl m (fun acc k => acc + (f k - g k)) 0 =
      Fin.foldl m (fun acc k => acc + f k) 0 - Fin.foldl m (fun acc k => acc + g k) 0 := by
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ - g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩)) 0 =
      Fin.foldl lim (fun acc (k : Fin lim) => acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 -
      Fin.foldl lim (fun acc (k : Fin lim) => acc + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) 0 := by
    intro lim; induction lim with
    | zero => intro _; rfl
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl)]; omega
  exact gen m (Nat.le_refl m)


theorem matMul_add_left {m : Nat} (A B C : Mat m) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  dsimp only [matMul, matAdd]
  have hfn : (fun acc k => acc + (A i k + B i k) * C k j) =
      (fun acc k => acc + (A i k * C k j + B i k * C k j)) := by
    funext acc k; rw [Int.add_mul]
  rw [hfn, foldl_add]

theorem matMul_sub_left {m : Nat} (A B C : Mat m) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j
  dsimp only [matMul, matSub]
  have hfn : (fun acc k => acc + (A i k - B i k) * C k j) =
      (fun acc k => acc + (A i k * C k j - B i k * C k j)) := by
    funext acc k; rw [Int.sub_mul]
  rw [hfn, foldl_sub]

theorem matMul_add_right {m : Nat} (A B C : Mat m) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  dsimp only [matMul, matAdd]
  have hfn : (fun acc k => acc + A i k * (B k j + C k j)) =
      (fun acc k => acc + (A i k * B k j + A i k * C k j)) := by
    funext acc k; rw [Int.mul_add]
  rw [hfn, foldl_add]

theorem matMul_sub_right {m : Nat} (A B C : Mat m) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  dsimp only [matMul, matSub]
  have hfn : (fun acc k => acc + A i k * (B k j - C k j)) =
      (fun acc k => acc + (A i k * B k j - A i k * C k j)) := by
    funext acc k; rw [Int.mul_sub]
  rw [hfn, foldl_sub]

/-! ### Умножение с матричной единицей `E_{u,v}` -/

theorem matMul_elemE_left {m : Nat} (u v : Fin m) (B : Mat m) (i j : Fin m) :
    matMul (elemE u v) B i j = if i = u then B v j else 0 := by
  dsimp only [matMul, elemE]
  by_cases hiu : i = u
  · rw [ite_eq_left hiu]
    rw [foldl_single m (fun k => (if i = u ∧ k = v then (1 : Int) else 0) * B k j) v]
    · rw [ite_eq_left ⟨hiu, rfl⟩, Int.one_mul]
    · intro k hkv
      rw [ite_eq_right (fun h => hkv h.2), Int.zero_mul]
  · rw [ite_eq_right hiu]
    apply foldl_zero; intro k
    rw [ite_eq_right (fun h => hiu h.1), Int.zero_mul]

theorem matMul_elemE_right {m : Nat} (A : Mat m) (u v : Fin m) (i j : Fin m) :
    matMul A (elemE u v) i j = if j = v then A i u else 0 := by
  dsimp only [matMul, elemE]
  by_cases hjv : j = v
  · rw [ite_eq_left hjv]
    rw [foldl_single m (fun k => A i k * (if k = u ∧ j = v then (1 : Int) else 0)) u]
    · rw [ite_eq_left ⟨rfl, hjv⟩, Int.mul_one]
    · intro k hku
      rw [ite_eq_right (fun h => hku h.1), Int.mul_zero]
  · rw [ite_eq_right hjv]
    apply foldl_zero; intro k
    rw [ite_eq_right (fun h => hjv h.2), Int.mul_zero]

/-! ### Часть 2 (Блок 2а): Скалярная линейность коммутатора и картановская диагональ -/

theorem matMul_smul_left {m : Nat} (c : Int) (A B : Mat m) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  funext i j
  dsimp only [matMul, matSmul]
  have gen : ∀ (lim : Nat) (hl : lim ≤ m),
      Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + (c * A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩) *
          B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 =
      c * Fin.foldl lim (fun acc (k : Fin lim) =>
        acc + A i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
          B ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 := by
    intro lim; induction lim with
    | zero => intro _; dsimp only [Fin.foldl]; rw [Int.mul_zero]
    | succ d ih =>
      intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hl), Int.mul_add, Int.mul_assoc]
  exact gen m (Nat.le_refl m)

theorem matComm_smul_left {m : Nat} (c : Int) (A B : Mat m) :
    matComm (matSmul c A) B = matSmul c (matComm A B) := by
  have hR : matMul B (matSmul c A) = matSmul c (matMul B A) := by
    funext i j
    dsimp only [matMul, matSmul]
    have gen : ∀ (lim : Nat) (hl : lim ≤ m),
        Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + B i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
            (c * A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j)) 0 =
        c * Fin.foldl lim (fun acc (k : Fin lim) =>
          acc + B i ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ *
            A ⟨k.val, Nat.lt_of_lt_of_le k.isLt hl⟩ j) 0 := by
      intro lim; induction lim with
      | zero => intro _; dsimp only [Fin.foldl]; rw [Int.mul_zero]
      | succ d ih =>
        intro hl; rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
        dsimp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hl), Int.mul_add]
        have hswap : B i ⟨d, hl⟩ * (c * A ⟨d, hl⟩ j) = c * (B i ⟨d, hl⟩ * A ⟨d, hl⟩ j) := by
          ac_rfl
        rw [hswap]
    exact gen m (Nat.le_refl m)
  funext i j
  dsimp only [matComm]
  rw [matMul_smul_left, hR]
  dsimp only [matSub, matSmul]
  rw [Int.mul_sub]

private theorem matMul_elemE_elemE {m : Nat} (a b c d i j : Fin m) :
    matMul (elemE a b) (elemE c d) i j =
      if b = c then (if i = a ∧ j = d then 1 else 0) else 0 := by
  rw [matMul_elemE_left]
  by_cases hia : i = a
  · rw [ite_eq_left hia]
    dsimp only [elemE]
    by_cases hbc : b = c
    · rw [ite_eq_left hbc]
      by_cases hjd : j = d
      · rw [ite_eq_left ⟨hbc, hjd⟩, ite_eq_left ⟨hia, hjd⟩]
      · rw [ite_eq_right (fun h => hjd h.2), ite_eq_right (fun h => hjd h.2)]
    · rw [ite_eq_right hbc, ite_eq_right (fun h => hbc h.1)]
  · rw [ite_eq_right hia]
    by_cases hbc : b = c
    · rw [ite_eq_left hbc, ite_eq_right (fun h => hia h.1)]
    · rw [ite_eq_right hbc]

/-- **Лемма 1 (Картановская диагональ):** `[S_{u,v}, A_{u,v}] = 2 H_{v,u}` при `u ≠ v`. -/
theorem comm_elemSym_elemSkew_eq_cartan {m : Nat} (u v : Fin m) (huv : u ≠ v) :
    matComm (elemSym u v) (elemSkew u v) = matSmul 2 (elemCartan v u) := by
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left, matMul_sub_right, matMul_sub_right,
      matMul_sub_left, matMul_add_right, matMul_add_right]
  funext i j
  dsimp only [matAdd, matSub, matSmul, elemCartan]
  rw [matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE]

  dsimp only [elemE]
  by_cases h1 : i = u ∧ j = u
  · by_cases h2 : i = v ∧ j = v
    · exact absurd (h1.1.symm.trans h2.1) huv
    · repeat' split
      all_goals first
        | contradiction
        | exact absurd ‹v = u› (Ne.symm huv)
        | exact absurd ‹u = v› huv
        | decide
  · by_cases h2 : i = v ∧ j = v
    · repeat' split
      all_goals first
        | contradiction
        | exact absurd ‹v = u› (Ne.symm huv)
        | exact absurd ‹u = v› huv
        | decide
    · repeat' split
      all_goals first
        | contradiction
        | exact absurd ‹v = u› (Ne.symm huv)
        | exact absurd ‹u = v› huv
        | decide

/-! ### Часть 2 (Блок 2б): Перенос корня и полная генерация базиса `sl(m)` -/

theorem elemSym_symm {m : Nat} (u v : Fin m) : elemSym u v = elemSym v u := by
  funext i j; dsimp only [elemSym, matAdd]; exact Int.add_comm _ _

/-- **Лемма 2 (Перенос корня по графу индексов):** `[S_{u,v}, A_{v,w}] = S_{u,w}` для попарно различных `u, v, w`. -/
theorem comm_elemSym_elemSkew_transport {m : Nat} (u v w : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    matComm (elemSym u v) (elemSkew v w) = elemSym u w := by
  dsimp only [matComm, elemSym, elemSkew]
  rw [matMul_add_left, matMul_sub_right, matMul_sub_right,
      matMul_sub_left, matMul_add_right, matMul_add_right]
  funext i j
  dsimp only [matAdd, matSub]
  rw [matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE,
      matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE]
  dsimp only [elemE]
  by_cases h1 : i = u ∧ j = w
  · by_cases h2 : i = w ∧ j = u
    · exact absurd (h1.1.symm.trans h2.1) huw
    · repeat' split
      all_goals first
        | contradiction
        | exact absurd ‹u = v› huv
        | exact absurd ‹v = u› (Ne.symm huv)
        | exact absurd ‹u = w› huw
        | exact absurd ‹w = u› (Ne.symm huw)
        | exact absurd ‹v = w› hvw
        | exact absurd ‹w = v› (Ne.symm hvw)
        | decide
  · by_cases h2 : i = w ∧ j = u
    · repeat' split
      all_goals first
        | contradiction
        | exact absurd ‹u = v› huv
        | exact absurd ‹v = u› (Ne.symm huv)
        | exact absurd ‹u = w› huw
        | exact absurd ‹w = u› (Ne.symm huw)
        | exact absurd ‹v = w› hvw
        | exact absurd ‹w = v› (Ne.symm hvw)
        | decide
    · repeat' split
      all_goals first
        | contradiction
        | exact absurd ‹u = v› huv
        | exact absurd ‹v = u› (Ne.symm huv)
        | exact absurd ‹u = w› huw
        | exact absurd ‹w = u› (Ne.symm huw)
        | exact absurd ‹v = w› hvw
        | exact absurd ‹w = v› (Ne.symm hvw)
        | decide

/-- **Индуктивное замыкание алгебры Ли**, порождённой множеством кососимметрических матриц `so(m)`
    и начальным симметрическим дефектом `c • S_{u₀, v₀}`. -/
inductive InDefectLieSpan {m : Nat} (c : Int) (u₀ v₀ : Fin m) : Mat m → Prop where
  | defect : InDefectLieSpan c u₀ v₀ (matSmul c (elemSym u₀ v₀))
  | skew (a b : Fin m) : InDefectLieSpan c u₀ v₀ (elemSkew a b)
  | comm {X Y : Mat m} :
      InDefectLieSpan c u₀ v₀ X → InDefectLieSpan c u₀ v₀ Y →
      InDefectLieSpan c u₀ v₀ (matComm X Y)

/-- **Теорема 1 (Порождение всех симметрических корней `c • S_{x, y}`):**
    Из одного ненулевого симметрического дефекта `c • S_{u₀, v₀}` (`u₀ ≠ v₀`)
    порождается `c • S_{x, y}` для **любой** пары `x ≠ y`. -/
theorem all_elemSym_in_span {m : Nat} (c : Int) (u₀ v₀ x y : Fin m)
    (h0 : u₀ ≠ v₀) (hxy : x ≠ y) :
    InDefectLieSpan c u₀ v₀ (matSmul c (elemSym x y)) := by
  have step_second : ∀ (a b z : Fin m), a ≠ b → a ≠ z →
      InDefectLieSpan c u₀ v₀ (matSmul c (elemSym a b)) →
      InDefectLieSpan c u₀ v₀ (matSmul c (elemSym a z)) := by
    intro a b z hab haz hS
    by_cases hbz : b = z
    · rw [← hbz]; exact hS
    · have htr := comm_elemSym_elemSkew_transport a b z hab haz hbz
      have hcomm := InDefectLieSpan.comm hS (InDefectLieSpan.skew b z)
      rw [matComm_smul_left, htr] at hcomm
      exact hcomm
  have step_any : ∀ (a b p q : Fin m), a ≠ b → p ≠ q →
      InDefectLieSpan c u₀ v₀ (matSmul c (elemSym a b)) →
      InDefectLieSpan c u₀ v₀ (matSmul c (elemSym p q)) := by
    intro a b p q hab hpq hS
    by_cases hap : a = p
    · rw [← hap]; exact step_second a b q hab (fun h => hpq (hap.symm.trans h)) hS
    · by_cases haq : a = q
      · have h_ap : InDefectLieSpan c u₀ v₀ (matSmul c (elemSym a p)) :=
          step_second a b p hab hap hS
        have h_pa : InDefectLieSpan c u₀ v₀ (matSmul c (elemSym p a)) := by
          rw [elemSym_symm]; exact h_ap
        rw [← haq]; exact h_pa
      · have h_aq : InDefectLieSpan c u₀ v₀ (matSmul c (elemSym a q)) :=
          step_second a b q hab haq hS
        have h_qa : InDefectLieSpan c u₀ v₀ (matSmul c (elemSym q a)) := by
          rw [elemSym_symm]; exact h_aq
        have h_qp : InDefectLieSpan c u₀ v₀ (matSmul c (elemSym q p)) :=
          step_second q a p (Ne.symm haq) (Ne.symm hpq) h_qa
        rw [elemSym_symm]; exact h_qp
  exact step_any u₀ v₀ x y h0 hxy InDefectLieSpan.defect

/-- **Теорема 2 (Порождение всего картановского подтора `2c • H_{y, x}`):**
    Для любой пары индексов `x ≠ y` картановская диагональ `2c • (E_{y,y} - E_{x,x})`
    лежит в алгебре Ли, порождённой `so(m)` и единственным дефектом `c • S_{u₀, v₀}`. -/
theorem all_elemCartan_in_span {m : Nat} (c : Int) (u₀ v₀ x y : Fin m)
    (h0 : u₀ ≠ v₀) (hxy : x ≠ y) :
    InDefectLieSpan c u₀ v₀ (matSmul (2 * c) (elemCartan y x)) := by
  have hS := all_elemSym_in_span c u₀ v₀ x y h0 hxy
  have hcomm := InDefectLieSpan.comm hS (InDefectLieSpan.skew x y)
  rw [matComm_smul_left, comm_elemSym_elemSkew_eq_cartan x y hxy] at hcomm
  have hsmul : matSmul c (matSmul 2 (elemCartan y x)) = matSmul (2 * c) (elemCartan y x) := by
    funext i j; dsimp only [matSmul]; ac_rfl
  rw [hsmul] at hcomm
  exact hcomm

/-! ### Часть 3: Выделение чистого корня `S_{u,v}` из разреженной матрицы `M` скобками Ли -/

/-- Универсальный коммутатор базисной единицы `E_{a,b}` с кососимметрическим генератором `A_{c,d}`. -/
theorem comm_elemE_elemSkew {m : Nat} (a b c d : Fin m) :
    matComm (elemE a b) (elemSkew c d) =
      matSub
        (matSub (if b = c then elemE a d else fun _ _ => 0)
                (if b = d then elemE a c else fun _ _ => 0))
        (matSub (if d = a then elemE c b else fun _ _ => 0)
                (if c = a then elemE d b else fun _ _ => 0)) := by
  dsimp only [matComm, elemSkew]
  rw [matMul_sub_right, matMul_sub_left]
  funext i j
  dsimp only [matSub]
  rw [matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE]
  simp only [elemE]
  repeat' split
  all_goals first | contradiction | omega

private theorem matComm_add_left {m : Nat} (A B C : Mat m) :
    matComm (matAdd A B) C = matAdd (matComm A C) (matComm B C) := by
  funext i j
  dsimp only [matComm]
  rw [matMul_add_left, matMul_add_right]
  dsimp only [matAdd, matSub]
  omega

private theorem matComm_elemSkew_apply {m : Nat} (X : Mat m) (a b r c : Fin m) :
    matComm X (elemSkew a b) r c =
      (if c = b then X r a else 0) - (if c = a then X r b else 0) -
      ((if r = a then X b c else 0) - (if r = b then X a c else 0)) := by
  dsimp only [matComm, elemSkew]
  rw [matMul_sub_right, matMul_sub_left]
  dsimp only [matSub]
  rw [matMul_elemE_right, matMul_elemE_right, matMul_elemE_left, matMul_elemE_left]

/-- **Шаг 3а:** Двойной коммутатор `[[M, A_{u,w}], A_{v,w'}]` переносит блок `(u, v)` в `(w, w')`
    для попарно различных индексов `u, v, w, w'` (требует `m ≥ 4`). -/
theorem extract_step1_K2 {m : Nat} (M : Mat m) (u v w w' : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (huw' : u ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hww' : w ≠ w')
    (hM_wv : M w v = 0) (hM_vw : M v w = 0)
    (hM_uw' : M u w' = 0) (hM_w'u : M w' u = 0)
    (hM_ww' : M w w' = 0) (hM_w'w : M w' w = 0)
    (hM_ww : M w w = 0) (hM_w'w' : M w' w' = 0) :
    matComm (matComm M (elemSkew u w)) (elemSkew v w') =
      matAdd (matSmul (M u v) (elemE w w')) (matSmul (M v u) (elemE w' w)) := by
  funext r c
  rw [matComm_elemSkew_apply]
  simp only [matComm_elemSkew_apply]
  dsimp only [matAdd, matSmul, elemE]
  by_cases hrw : r = w
  · subst hrw
    rw [ite_eq_right hww', ite_eq_right (Ne.symm huw)]
    by_cases hcw' : c = w'
    · subst hcw'
      rw [ite_eq_left rfl, ite_eq_right hvw', ite_eq_right hww', ite_eq_right (Ne.symm huw),
          ite_eq_right (Ne.symm hvw), ite_eq_right huv, hM_wv, hM_ww]
      simp only [hww', Ne.symm hww', and_self, false_and, ite_true, ite_false]
      omega
    · rw [ite_eq_right hcw']
      simp only [hcw', and_false, ite_false]
      by_cases hcv : c = v
      · subst hcv
        rw [ite_eq_left rfl, ite_eq_right (Ne.symm hvw), ite_eq_right (Ne.symm huv), hM_wv, hM_ww]
        simp only [hvw, and_false, ite_false]
        omega
      · rw [ite_eq_right hcv]
        by_cases hcu : c = u
        · subst hcu
          rw [ite_eq_right (Ne.symm huw'), ite_eq_left rfl, hM_ww']
          simp only [Ne.symm huw, and_false, ite_false]
          omega
        · rw [ite_eq_right hcu]
          simp only [Ne.symm hww', false_and, ite_false]
          omega
  · by_cases hrw' : r = w'
    · subst hrw'
      rw [ite_eq_right (Ne.symm huw'), ite_eq_right (Ne.symm hww')]
      simp only [hrw, false_and, ite_false]
      by_cases hcw : c = w
      · subst hcw
        rw [ite_eq_right hww', ite_eq_right hvw, ite_eq_left rfl, ite_eq_right (Ne.symm huw),
            ite_eq_right huv, ite_eq_right (Ne.symm hvw'), hM_vw, hM_w'w']
        simp only [and_self, ite_true]
        omega
      · rw [ite_eq_right hcw]
        simp only [hcw, and_false, ite_false]
        by_cases hcw' : c = w'
        · subst hcw'
          rw [ite_eq_left rfl, ite_eq_right hvw', ite_eq_right hww', ite_eq_right (Ne.symm huw),
              hM_w'u, hM_w'w, hM_w'w']
          omega
        · rw [ite_eq_right hcw']
          by_cases hcv : c = v
          · subst hcv
            rw [ite_eq_left rfl, ite_eq_right hvw, ite_eq_right (Ne.symm huv), hM_w'u, hM_w'w]
            omega
          · rw [ite_eq_right hcv]
            by_cases hcu : c = u
            · subst hcu
              rw [ite_eq_left rfl, hM_w'w']
              omega
            · rw [ite_eq_right hcu]
              omega
    · simp only [hrw, hrw', false_and, ite_false]
      by_cases hrv : r = v
      · subst hrv
        rw [ite_eq_right (Ne.symm huv), ite_eq_right hvw]
        by_cases hcw' : c = w'
        · subst hcw'
          rw [ite_eq_left rfl, ite_eq_right hvw', ite_eq_right hww', ite_eq_right (Ne.symm huw),
              hM_vw, hM_w'w, hM_w'u]
          omega
        · rw [ite_eq_right hcw']
          by_cases hcv : c = v
          · subst hcv
            rw [ite_eq_left rfl, ite_eq_right hvw, ite_eq_right (Ne.symm huv), hM_vw, hM_w'w]
            omega
          · rw [ite_eq_right hcv]
            by_cases hcw : c = w
            · subst hcw
              rw [ite_eq_left rfl, ite_eq_right (Ne.symm huw), hM_vw, hM_w'u]
              omega
            · rw [ite_eq_right hcw]
              by_cases hcu : c = u
              · subst hcu
                rw [ite_eq_left rfl, hM_w'w]
                omega
              · rw [ite_eq_right hcu]
                omega
        by_cases hru : r = u
        · subst hru
          rw [ite_eq_left rfl, ite_eq_right huw]
          by_cases hcw' : c = w'
          · subst hcw'
            rw [ite_eq_left rfl, ite_eq_right hvw', ite_eq_right hww', ite_eq_right (Ne.symm huw),
                hM_uw', hM_ww, hM_ww']
            omega
          · rw [ite_eq_right hcw']
            by_cases hcv : c = v
            · subst hcv
              rw [ite_eq_left rfl, ite_eq_right hvw, ite_eq_right (Ne.symm huv), hM_uw', hM_ww]
              omega
            · rw [ite_eq_right hcv]
              by_cases hcw : c = w
              · subst hcw
                rw [ite_eq_left rfl, ite_eq_right (Ne.symm huw), hM_uw', hM_ww]
                omega
              · rw [ite_eq_right hcw]
                by_cases hcu : c = u
                · subst hcu
                  rw [ite_eq_left rfl, hM_ww]
                  omega
                · rw [ite_eq_right hcu]
                  omega
        · rw [ite_eq_right hru]
          by_cases hcw' : c = w'
          · subst hcw'
            rw [ite_eq_left rfl, ite_eq_right hvw', ite_eq_right hww', ite_eq_right (Ne.symm huw),
                hM_wv]
            omega
          · rw [ite_eq_right hcw']
            by_cases hcv : c = v
            · subst hcv
              rw [ite_eq_left rfl, ite_eq_right hvw, ite_eq_right (Ne.symm huv), hM_ww']
              omega
            · rw [ite_eq_right hcv]
              by_cases hcw : c = w
              · subst hcw
                rw [ite_eq_left rfl, ite_eq_right (Ne.symm huw)]
                omega
              · rw [ite_eq_right hcw]
                by_cases hcu : c = u
                · subst hcu
                  rw [ite_eq_left rfl]
                  omega
                · rw [ite_eq_right hcu]
                  omega
 
private theorem comm_elemE_elemSkew_step2_first {m : Nat} (u w w' : Fin m)
    (huw : u ≠ w) (huw' : u ≠ w') (hww' : w ≠ w') :
    matComm (elemE w w') (elemSkew w u) = elemE u w' := by
  dsimp only [matComm, elemSkew]
  rw [matMul_sub_right, matMul_sub_left]
  funext r c
  dsimp only [matSub]
  rw [matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE]
  dsimp only [elemE]
  by_cases h : r = u ∧ c = w'
  · repeat' split
    all_goals first
      | contradiction
      | exact absurd ‹u = w› huw
      | exact absurd ‹w = u› (Ne.symm huw)
      | exact absurd ‹u = w'› huw'
      | exact absurd ‹w' = u› (Ne.symm huw')
      | exact absurd ‹w = w'› hww'
      | exact absurd ‹w' = w› (Ne.symm hww')
      | decide
  · repeat' split
    all_goals first
      | contradiction
      | exact absurd ‹u = w› huw
      | exact absurd ‹w = u› (Ne.symm huw)
      | exact absurd ‹u = w'› huw'
      | exact absurd ‹w' = u› (Ne.symm huw')
      | exact absurd ‹w = w'› hww'
      | exact absurd ‹w' = w› (Ne.symm hww')
      | decide

private theorem comm_elemE_elemSkew_step2_second {m : Nat} (u w w' : Fin m)
    (huw : u ≠ w) (huw' : u ≠ w') (hww' : w ≠ w') :
    matComm (elemE w' w) (elemSkew w u) = elemE w' u := by
  dsimp only [matComm, elemSkew]
  rw [matMul_sub_right, matMul_sub_left]
  funext r c
  dsimp only [matSub]
  rw [matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE]
  dsimp only [elemE]
  by_cases h : r = w' ∧ c = u
  · repeat' split
    all_goals first
      | contradiction
      | exact absurd ‹u = w› huw
      | exact absurd ‹w = u› (Ne.symm huw)
      | exact absurd ‹u = w'› huw'
      | exact absurd ‹w' = u› (Ne.symm huw')
      | exact absurd ‹w = w'› hww'
      | exact absurd ‹w' = w› (Ne.symm hww')
      | decide
  · repeat' split
    all_goals first
      | contradiction
      | exact absurd ‹u = w› huw
      | exact absurd ‹w = u› (Ne.symm huw)
      | exact absurd ‹u = w'› huw'
      | exact absurd ‹w' = u› (Ne.symm huw')
      | exact absurd ‹w = w'› hww'
      | exact absurd ‹w' = w› (Ne.symm hww')
      | decide

/-- **Шаг 3б:** Коммутирование с `A_{w,u}` переводит блок из `(w, w')` в `(u, w')`. -/
theorem extract_step2_K3 {m : Nat} (α β : Int) (u w w' : Fin m)
    (huw : u ≠ w) (huw' : u ≠ w') (hww' : w ≠ w') :
    matComm (matAdd (matSmul α (elemE w w')) (matSmul β (elemE w' w))) (elemSkew w u) =
      matAdd (matSmul α (elemE u w')) (matSmul β (elemE w' u)) := by
  rw [matComm_add_left, matComm_smul_left, matComm_smul_left,
      comm_elemE_elemSkew_step2_first u w w' huw huw' hww',
      comm_elemE_elemSkew_step2_second u w w' huw huw' hww']

private theorem comm_elemE_elemSkew_first {m : Nat} (u v w' : Fin m)
    (huv : u ≠ v) (huw' : u ≠ w') (hvw' : v ≠ w') :
    matComm (elemE u w') (elemSkew w' v) = elemE u v := by
  dsimp only [matComm, elemSkew]
  rw [matMul_sub_right, matMul_sub_left]
  funext r c
  dsimp only [matSub]
  rw [matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE]
  dsimp only [elemE]
  by_cases h : r = u ∧ c = v
  · repeat' split
    all_goals first
      | contradiction
      | exact absurd ‹v = u› (Ne.symm huv)
      | exact absurd ‹w' = u› (Ne.symm huw')
      | exact absurd ‹w' = v› (Ne.symm hvw')
      | decide
  · repeat' split
    all_goals first
      | contradiction
      | exact absurd ‹v = u› (Ne.symm huv)
      | exact absurd ‹w' = u› (Ne.symm huw')
      | exact absurd ‹w' = v› (Ne.symm hvw')
      | decide

private theorem comm_elemE_elemSkew_second {m : Nat} (u v w' : Fin m)
    (huv : u ≠ v) (huw' : u ≠ w') (hvw' : v ≠ w') :
    matComm (elemE w' u) (elemSkew w' v) = elemE v u := by
  dsimp only [matComm, elemSkew]
  rw [matMul_sub_right, matMul_sub_left]
  funext r c
  dsimp only [matSub]
  rw [matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE, matMul_elemE_elemE]
  dsimp only [elemE]
  by_cases h : r = v ∧ c = u
  · repeat' split
    all_goals first
      | contradiction
      | exact absurd ‹u = v› huv
      | exact absurd ‹u = w'› huw'
      | exact absurd ‹v = w'› hvw'
      | decide
  · repeat' split
    all_goals first
      | contradiction
      | exact absurd ‹u = v› huv
      | exact absurd ‹u = w'› huw'
      | exact absurd ‹v = w'› hvw'
      | decide

/-- **Шаг 3в:** Коммутирование с `A_{w',v}` возвращает блок из `(u, w')` в `(u, v)`. -/
theorem extract_step3_K4 {m : Nat} (α β : Int) (u v w' : Fin m)
    (huv : u ≠ v) (huw' : u ≠ w') (hvw' : v ≠ w') :
    matComm (matAdd (matSmul α (elemE u w')) (matSmul β (elemE w' u))) (elemSkew w' v) =
      matAdd (matSmul α (elemE u v)) (matSmul β (elemE v u)) := by
  rw [matComm_add_left, matComm_smul_left, matComm_smul_left,
      comm_elemE_elemSkew_first u v w' huv huw' hvw',
      comm_elemE_elemSkew_second u v w' huv huw' hvw']

/-- **Лемма 3 (Лиево выделение блока `(u, v)` — итоговая сборка).** -/
theorem extract_root_block_by_comm {m : Nat} (M : Mat m) (u v w w' : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (huw' : u ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hww' : w ≠ w')
    (hM_wv : M w v = 0) (hM_vw : M v w = 0)
    (hM_uw' : M u w' = 0) (hM_w'u : M w' u = 0)
    (hM_ww' : M w w' = 0) (hM_w'w : M w' w = 0)
    (hM_ww : M w w = 0) (hM_w'w' : M w' w' = 0) :
    let K1 := matComm M (elemSkew u w)
    let K2 := matComm K1 (elemSkew v w')
    let K3 := matComm K2 (elemSkew w u)
    let K4 := matComm K3 (elemSkew w' v)
    K4 = matAdd (matSmul (M u v) (elemE u v)) (matSmul (M v u) (elemE v u)) := by
  intro K1 K2 K3 K4
  dsimp only [K4, K3, K2, K1]
  rw [extract_step1_K2 M u v w w' huv huw huw' hvw hvw' hww'
        hM_wv hM_vw hM_uw' hM_w'u hM_ww' hM_w'w hM_ww hM_w'w',
      extract_step2_K3 (M u v) (M v u) u w w' huw huw' hww',
      extract_step3_K4 (M u v) (M v u) u v w' huv huw' hvw']

/-- **Следствие (Мост на генерацию всей `sl(m)`):**
    Если `M u v = c` и `M v u = c`, то 4-кратный коммутатор с кососимметрическими
    генераторами даёт чистый симметрический корень `c • S_{u,v}`, запускающий
    порождение всего базиса `sl(m)`. -/
theorem extract_symRoot_from_equal_entries {m : Nat} (M : Mat m) (c : Int) (u v w w' : Fin m)
    (huv : u ≠ v) (huw : u ≠ w) (huw' : u ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hww' : w ≠ w')
    (hM_wv : M w v = 0) (hM_vw : M v w = 0)
    (hM_uw' : M u w' = 0) (hM_w'u : M w' u = 0)
    (hM_ww' : M w w' = 0) (hM_w'w : M w' w = 0)
    (hM_ww : M w w = 0) (hM_w'w' : M w' w' = 0)
    (hM_uv : M u v = c) (hM_vu : M v u = c) :
    matComm (matComm (matComm (matComm M (elemSkew u w)) (elemSkew v w')) (elemSkew w u))
      (elemSkew w' v) = matSmul c (elemSym u v) := by
  rw [extract_root_block_by_comm M u v w w' huv huw huw' hvw hvw' hww'
        hM_wv hM_vw hM_uw' hM_w'u hM_ww' hM_w'w hM_ww hM_w'w', hM_uv, hM_vu]
  funext r c'
  dsimp only [matAdd, matSmul, elemSym]
  rw [Int.mul_add]

end CliffordOdd.SlGeneration

#print axioms CliffordOdd.SlGeneration.all_elemSym_in_span
#print axioms CliffordOdd.SlGeneration.all_elemCartan_in_span
#print axioms CliffordOdd.SlGeneration.extract_root_block_by_comm
#print axioms CliffordOdd.SlGeneration.extract_symRoot_from_equal_entries
