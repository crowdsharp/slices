import New.Data.AdmissibleData

/-! Set-up for this proof: size bookkeeping for the data of this proof.

This file: Logarithmic size calculus (upper and lower exponent bounds) for the parameters of the
data. -/

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

noncomputable section

open Real Set Finset Nat NeZero

namespace Data

variable {P} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u}

/-- A bound on the size of the real F on a logarithmic scale: |F| ≤ exp(l) if u is true, and
exp(l) ≤ F if u is false. -/
class HasLogBound (D : Data P) (u : Bool) F (l :
  outParam ℝ) where out : ite u (|F| ≤ exp l) (exp l ≤ F)

lemma c_ge : 64 ≤ P.c ∧ P.N₀ ≤ P.c ∧ P.d ≤ P.c ∧ φ P.N₀ ≤ P.c := by
  grw [totient_le]; grind [Parameters.c, sum_nonneg, ofNat_lt_cast, P.lt_d]

attribute [local grind!] HasLogBound NeZero exp_pos exp_log exp_zero add_one_le_exp inv_anti₀
  one_le_cast ceil_lt_add_one le_ceil ceil_eq_zero s_le log_mul

lemma r_odd : Odd D.r := by grind [D.r_pow]

/-- The number m of the data is even. -/
lemma m_even : Even D.m := by grind [D.m_pow]

attribute [grind! .] c_ge r_odd m_even

lemma placeClass_of_thick : ∀ σ ∈ D.thick, P.placeClass ⟨_, rfl⟩ σ = -1 :=
  D.thick_eq_neg_one_mod _ ⟨_, rfl⟩

/-- For reals F and l, the statement that |F| ≤ exp(l). -/
abbrev HasLogUpper := D.HasLogBound true

/-- For reals F and l, the statement that exp(l) ≤ F. -/
abbrev HasLogLower := D.HasLogBound false

lemma HasLogBound.pos [D.HasLogLower F l] : 0 < F := by grind

section

variable {D} [HasLogBound D u F l] [HasLogBound D u G l']

lemma HasLogBound.of_mem_Icc {l} (G H := F) [D.HasLogLower G l] [D.HasLogUpper H l'] (e :
  F ∈ Icc G H := by simp) (a : ite u (l' ≤ c)
  (c ≤ l) := by cases u <;> grind [D.scale]) : HasLogBound D u F c := by grind [=_ exp_le_exp]

instance (priority := low) hasLogBound_natCast [NeZero A] :
  HasLogBound D u A (ite u A 0) := by grind

instance (priority := low) [A.AtLeastTwo] : HasLogBound D u ofNat(A) (ite u ofNat(A) 0) :=
  hasLogBound_natCast

instance : HasLogBound D u 1 0 := by grind

instance : HasLogBound D u c.exp c := by grind

instance hasLogBound_mul : HasLogBound D u (F * G) (l + l') := by grind [exp_add, mul_le_mul]

instance hasLogBound_add : HasLogBound D u (F + G) (max l l' + ite u 1 0) := ⟨by
  split; grw [exp_add, ← exp_one_gt_two, exp_monotone.map_max]; repeat grind⟩

instance [D.HasLogLower F l] : D.HasLogUpper F⁻¹ (-l) := by grind [exp_neg]

instance [D.HasLogUpper F l] [D.HasLogLower F l'] : D.HasLogLower F⁻¹ (-l) := by grind [exp_neg]

instance [HasLogBound D u G⁻¹ l'] : HasLogBound D u (F / G) (l + l') := by
  rw [div_eq_mul_inv]
  exact hasLogBound_mul (D := D) (u := u) (F := F) (G := G⁻¹) (l := l) (l' := l')

instance : HasLogBound D u (F ^ A) (A * l) := by grind [exp_nat_mul, pow_le_pow_left₀]

instance : HasLogBound D u √F (l / 2) := by grind [exp_half, abs_le_sqrt, Real.le_sqrt]

instance [HasLogBound D u (A * B) l] : HasLogBound D u ↑(A * B) l := by simpa

instance [HasLogBound D u (A + B) l] : HasLogBound D u ↑(A + B) l := by simpa

instance [HasLogBound D u (A ^ B) l] : HasLogBound D u ↑(A ^ B) l := by simpa

instance [D.HasLogUpper (|F| + 1) c] : HasLogBound D u ⌈F⌉₊ (ite u c l) := by grind

end

section

variable {D}

private lemma logScales_pos (D : Data P) : 0 < D.logX ∧ 0 < D.logX₁ ∧ 0 < D.logB := by
  have hc : 0 < P.c := lt_of_lt_of_le (by norm_num) (c_ge (P := P)).1
  have hb : 0 < log D.logB := lt_of_lt_of_le (mul_pos (by norm_num) hc) D.scale.1
  have hx : 0 < D.logX := lt_of_lt_of_le (mul_pos (by norm_num) hb) D.scale.2.1
  have hx₁ : 0 < D.logX₁ := lt_of_lt_of_le (mul_pos (by norm_num) hx) D.scale.2.2.1
  exact ⟨hx, hx₁, lt_of_lt_of_le (mul_pos (by norm_num) hx₁) D.scale.2.2.2.1⟩

instance : HasLogBound D u D.logB D.logB.log := ⟨by
  have hb := (logScales_pos D).2.2
  simp only [exp_log hb, abs_of_pos hb, le_refl, ite_self]⟩

instance : HasLogBound D u D.logX₁ D.logX₁.log := ⟨by
  have hx₁ := (logScales_pos D).2.1
  simp only [exp_log hx₁, abs_of_pos hx₁, le_refl, ite_self]⟩

instance : D.HasLogUpper D.s D.logX₁.log := ⟨by
  change |(D.s : ℝ)| ≤ exp (log D.logX₁)
  have ⟨hx, hx₁, _⟩ := logScales_pos D
  rw [exp_log hx₁, abs_of_nonneg (Nat.cast_nonneg _)]
  exact D.s_le.trans (by linarith only [hx, D.scale.2.2.1])⟩

end

section

variable {D} [HasLogBound D u F l] [HasLogBound D u G l']

variable [D.HasLogUpper F l]

lemma hasLogUpper_of_abs_le : |G| ≤ F → D.HasLogUpper G l := by grind

lemma hasLogUpper_of_le_of_nonneg (e : G ≤ F) (h : 0 ≤ G := by positivity) :
  D.HasLogUpper G l := by grind

instance : D.HasLogUpper |F| l := by grind

instance [D.HasLogUpper G l'] : D.HasLogUpper (F - G) (max l l' + 1) :=
  hasLogUpper_of_abs_le (abs_sub ..)

instance (priority := low) [D.HasLogLower F l'] :
  D.HasLogUpper F.log (max (99 + D.logB.log) (max l (-l') - 99 *
  D.logB) + 1) := hasLogUpper_of_abs_le (F := 99 * D.logB + exp _) (by grind [exp_le_exp])

variable (D) [D.HasLogUpper A l] [D.HasLogLower G l'] [D.HasLogLower B l']
  (e : l < l' := by clear_aux_decl; clear * - D; (repeat clear ‹_›); grind (splits := 99) [D.scale])

lemma hasLogUpper_of_le : B ≤ A → D.HasLogUpper B l := by grind [cast_le]

lemma hasLogLower_of_le : G ≤ F → D.HasLogLower F l' := by grind

include D e

protected lemma lt_of_hasLogBound : F < G := by grind [=_ exp_lt_exp]

/-- If |F| ≤ exp l, exp l' ≤ G and l < l', then F ≤ G. The exponents are found by instance search,
and l < l' is by default proved from the scale conditions of the data. -/
protected lemma le_of_hasLogBound : F ≤ G := (D.lt_of_hasLogBound e).le

lemma nat_lt_of_hasLogBound : A < B := cast_lt.1 (D.lt_of_hasLogBound e)

lemma nat_le_of_hasLogBound : A ≤ B := (D.nat_lt_of_hasLogBound e).le

end

instance : HasLogBound D u π (ite u 4 0) := by grind [two_le_pi, pi_le_four]

instance : HasLogBound D u D.m (D.logX / 2 + ite u 2 0) := ⟨by
  cases u
  · simpa using D.m_mem.1
  · change |(D.m : ℝ)| ≤ exp (D.logX / 2 + 2)
    rw [abs_of_nonneg (Nat.cast_nonneg D.m), exp_add]
    have h : (2 : ℝ) ≤ exp 2 := by linarith only [add_one_le_exp (2 : ℝ)]
    exact D.m_mem.2.trans (by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left h (exp_pos (D.logX / 2)).le)⟩

instance : HasLogBound D u D.r (5 * D.logX + ite u 3 0) := ⟨by
  cases u
  · simpa using D.r_mem.1
  · change |(D.r : ℝ)| ≤ exp (5 * D.logX + 3)
    rw [abs_of_nonneg (Nat.cast_nonneg D.r), exp_add]
    have h : (3 : ℝ) ≤ exp 3 := by linarith only [add_one_le_exp (3 : ℝ)]
    exact D.r_mem.2.trans (by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left h (exp_pos (5 * D.logX)).le)⟩

instance : D.HasLogUpper P.c D.logB.log := ⟨by
  have hc : 0 ≤ P.c := le_trans (by norm_num) (c_ge (P := P)).1
  have hb := (logScales_pos D).2.2
  change |P.c| ≤ exp (log D.logB)
  rw [abs_of_nonneg hc, exp_log hb]
  exact (show P.c ≤ log D.logB by linarith only [hc, D.scale.1]).trans (log_le_self hb.le)⟩

lemma le_m : 10000 ≤ D.m := by
  have hc : (64 : ℝ) ≤ P.c := (c_ge (P := P)).1
  have hx : (10000 : ℝ) ≤ D.logX / 2 := by
    linarith only [hc, D.scale.1, D.scale.2.1]
  have he : (10000 : ℝ) ≤ exp (D.logX / 2) := by
    linarith only [hx, add_one_le_exp (D.logX / 2)]
  exact_mod_cast he.trans D.m_mem.1

private lemma m_le_half_r (D : Data P) : (D.m : ℝ) ≤ (D.r : ℝ) / 2 := by
  have hc : (64 : ℝ) ≤ P.c := (c_ge (P := P)).1
  have hx : 1 ≤ D.logX := by linarith only [hc, D.scale.1, D.scale.2.1]
  have h : (4 : ℝ) ≤ exp 4 := by linarith only [add_one_le_exp (4 : ℝ)]
  have he : exp (4 + D.logX / 2) ≤ exp (5 * D.logX) :=
    exp_le_exp.2 (by linarith only [hx])
  rw [exp_add] at he
  have h₄ := mul_le_mul_of_nonneg_right h (exp_pos (D.logX / 2)).le
  linarith only [D.m_mem.2, D.r_mem.1, he, h₄]

@[grind! .] lemma r_add : D.r + 1 = D.k + D.m := by
  have hr : (D.m : ℝ) ≤ D.r := by linarith only [m_le_half_r D, (Nat.cast_nonneg D.r : (0 : ℝ) ≤ (D.r : ℝ))]
  have hn : D.m ≤ D.r := by exact_mod_cast hr
  exact (Nat.sub_add_cancel (hn.trans (Nat.le_succ _))).symm

lemma k_le_r : D.k ≤ D.r := by
  have := D.r_add
  have := D.le_m
  omega

instance : HasLogBound D u D.k (5 * D.logX + ite u 3 (-2)) := ⟨by
  have hr : (D.m : ℝ) ≤ D.r := by linarith only [m_le_half_r D, (Nat.cast_nonneg D.r : (0 : ℝ) ≤ (D.r : ℝ))]
  have hNat : D.m ≤ D.r := by exact_mod_cast hr
  have hk : (D.k : ℝ) = (D.r : ℝ) + 1 - D.m := by
    simp [k, Nat.cast_sub (hNat.trans (Nat.le_succ _))]
  cases u
  · change exp (5 * D.logX - 2) ≤ (D.k : ℝ)
    rw [exp_sub]
    have h₂ : (2 : ℝ) ≤ exp 2 := by linarith only [add_one_le_exp (2 : ℝ)]
    calc
      exp (5 * D.logX) / exp 2 ≤ exp (5 * D.logX) / 2 :=
        div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) h₂
      _ ≤ (D.k : ℝ) := by linarith only [hk, D.r_mem.1, m_le_half_r D]
  · change |(D.k : ℝ)| ≤ exp (5 * D.logX + 3)
    rw [abs_of_nonneg (Nat.cast_nonneg _), exp_add, mul_comm (exp (5 * D.logX))]
    have h₃ : (3 : ℝ) ≤ exp 3 := by linarith only [add_one_le_exp (3 : ℝ)]
    exact (Nat.cast_le.2 D.k_le_r).trans (D.r_mem.2.trans
      (mul_le_mul_of_nonneg_right h₃ (exp_pos (5 * D.logX)).le))⟩

instance : HasLogBound D u D.t (5 * D.logX + ite u 8 0) := ⟨by
  cases u
  · change exp (5 * D.logX + 0) ≤ (D.t : ℝ)
    simp only [add_zero, t, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [D.r_mem.1, (Nat.cast_nonneg D.r : (0 : ℝ) ≤ (D.r : ℝ))]
  · change |(D.t : ℝ)| ≤ exp (5 * D.logX + 8)
    rw [abs_of_nonneg (Nat.cast_nonneg _), exp_add]
    have h₁₅ : (15 : ℝ) ≤ exp 8 := by
      have h₄ : (5 : ℝ) ≤ exp 4 := by linarith only [add_one_le_exp (4 : ℝ)]
      have h := mul_le_mul h₄ h₄ (by norm_num) (exp_pos 4).le
      rw [← exp_add] at h
      norm_num at h
      exact (by norm_num : (15 : ℝ) ≤ 25).trans h
    have H := mul_le_mul_of_nonneg_left h₁₅ (exp_pos (5 * D.logX)).le
    simp only [t, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [D.r_mem.2, H]⟩

instance [HasLogBound D u (D.m ^ 22) l] :
  HasLogBound D u (ofNat(2) ^ D.s) l := by cases D.m_pow; simp_all [pow_mul]

instance : HasLogBound D u (towerDeg D.s) (11 * D.logX + ite u (D.logB.log / 5) 0) := ⟨by
  have hPow : (2 : ℝ) ^ D.s = (D.m : ℝ) ^ 22 := by
    obtain ⟨e, he, hs⟩ := D.m_pow
    rw [he, hs, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  have hTower : (towerDeg D.s : ℝ) =
      (3 : ℝ) ^ (Nat.log 3 D.s + 5) * (D.m : ℝ) ^ 22 := by
    simp [towerDeg, hPow]
  have hExp : exp (D.logX / 2) ^ 22 = exp (11 * D.logX) := by
    rw [← exp_nat_mul]
    congr 1
    norm_num
    ring
  cases u
  · change exp (11 * D.logX + 0) ≤ (towerDeg D.s : ℝ)
    rw [add_zero, ← hExp, hTower]
    exact (pow_le_pow_left₀ (exp_pos _).le D.m_mem.1 _).trans
      (le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg _) _) (one_le_pow₀ (by norm_num)))
  · change |(towerDeg D.s : ℝ)| ≤ exp (11 * D.logX + log D.logB / 5)
    rw [abs_of_nonneg (Nat.cast_nonneg _), exp_add, hTower, pow_add]
    have hc : (64 : ℝ) ≤ P.c := (c_ge (P := P)).1
    have hx : 1 ≤ D.logX := by linarith only [hc, D.scale.1, D.scale.2.1]
    have hs : (D.s : ℝ) + 1 ≤ D.logX₁ := by linarith only [hx, D.s_le, D.scale.2.2.1]
    have hs₀ : 0 < (D.s : ℝ) + 1 := by positivity
    have hLog : (3 : ℝ) ^ Nat.log 3 D.s ≤ (D.s : ℝ) + 1 := by
      exact_mod_cast Nat.pow_log_le_add_one 3 D.s
    have hFactor : ((3 : ℝ) ^ 5 * (2 : ℝ) ^ 22) * ((D.s : ℝ) + 1) ≤
        exp (log D.logB / 5) := by
      have hpos : 0 < ((3 : ℝ) ^ 5 * (2 : ℝ) ^ 22) * ((D.s : ℝ) + 1) := by positivity
      rw [← exp_log hpos]
      apply exp_le_exp.2
      rw [log_mul (by norm_num) hs₀.ne', log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      have hₛ := log_le_log hs₀ hs
      have h₃ := log_le_self (by norm_num : (0 : ℝ) ≤ 3)
      have h₂ := log_le_self (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [hₛ, h₃, h₂, hc, D.scale.1, D.scale.2.2.2.2]
    have hM : (D.m : ℝ) ^ 22 ≤ (2 : ℝ) ^ 22 * exp (11 * D.logX) := by
      rw [← hExp, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) D.m_mem.2 _
    calc
      (3 : ℝ) ^ Nat.log 3 D.s * (3 : ℝ) ^ 5 * (D.m : ℝ) ^ 22 ≤
          ((D.s : ℝ) + 1) * (3 : ℝ) ^ 5 * ((2 : ℝ) ^ 22 * exp (11 * D.logX)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hLog (by positivity)) hM
          (by positivity) (by positivity)
      _ = exp (11 * D.logX) * (((3 : ℝ) ^ 5 * (2 : ℝ) ^ 22) * ((D.s : ℝ) + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hFactor (exp_pos _).le⟩

/-- `x¹¹ ≤ f ≤ e^c x¹¹ (log b)^{1/5}`. -/
instance hasLogBound_f : HasLogBound D u D.f (11 * D.logX + ite u (D.logB.log / 5 + P.c) 0) :=
  f.eq_1 D ▸ P.card_infinitePlace_E _ ▸ .of_mem_Icc

instance {S : Finset D.Φ} [D.HasLogUpper D.f l] : D.HasLogUpper #S l :=
  D.hasLogUpper_of_le (card_le_univ _)

instance : HasLogBound D u (D.n D.m) (5.5 * D.logX + ite u 12 0) := ⟨by
  have hn : (D.n D.m : ℝ) =
      (D.k : ℝ) + (D.m : ℝ) * (5 * (D.r : ℝ) + 1) := by
    simp [n, t]
  have hm : (1 : ℝ) ≤ D.m := by exact_mod_cast (show 1 ≤ D.m from le_trans (by decide) D.le_m)
  have hr : (1 : ℝ) ≤ D.r := by
    linarith only [m_le_half_r D, hm]
  have hr₀ : (0 : ℝ) ≤ D.r := le_trans (by norm_num) hr
  have hl : exp (5.5 * D.logX) ≤ (D.m : ℝ) * D.r := by
    rw [show (5.5 : ℝ) * D.logX = D.logX / 2 + 5 * D.logX by ring, exp_add]
    exact mul_le_mul D.m_mem.1 D.r_mem.1 (exp_pos _).le (Nat.cast_nonneg _)
  have hu : (D.m : ℝ) * D.r ≤ 6 * exp (5.5 * D.logX) := by
    rw [show (5.5 : ℝ) * D.logX = D.logX / 2 + 5 * D.logX by ring, exp_add]
    calc
      (D.m : ℝ) * D.r ≤ (2 * exp (D.logX / 2)) * (3 * exp (5 * D.logX)) :=
        mul_le_mul D.m_mem.2 D.r_mem.2 hr₀ (by positivity)
      _ = _ := by ring
  cases u
  · change exp (5.5 * D.logX + 0) ≤ (D.n D.m : ℝ)
    rw [add_zero]
    have hkr : (0 : ℝ) ≤ D.k := Nat.cast_nonneg _
    have hmr : (0 : ℝ) ≤ (D.m : ℝ) * D.r := mul_nonneg (Nat.cast_nonneg _) hr₀
    exact hl.trans (by rw [hn]; nlinarith only [hr, hm, hkr, hmr])
  · change |(D.n D.m : ℝ)| ≤ exp (5.5 * D.logX + 12)
    rw [abs_of_nonneg (Nat.cast_nonneg _), exp_add]
    have h₇ : (7 : ℝ) ≤ exp 6 := by linarith only [add_one_le_exp (6 : ℝ)]
    have h₄₂ : (42 : ℝ) ≤ exp 12 := by
      have H := mul_le_mul h₇ h₇ (by norm_num) (exp_pos 6).le
      rw [← exp_add] at H
      norm_num at H
      exact (by norm_num : (42 : ℝ) ≤ 49).trans H
    have hk : (D.k : ℝ) ≤ D.r := by exact_mod_cast D.k_le_r
    have H := mul_le_mul_of_nonneg_left h₄₂ (exp_pos (5.5 * D.logX)).le
    rw [hn]
    have hmr₁ := mul_nonneg (sub_nonneg.2 hm) hr₀
    have hmr₂ := mul_nonneg (Nat.cast_nonneg D.m : (0 : ℝ) ≤ D.m) (sub_nonneg.2 hr)
    nlinarith only [hk, hu, H, hmr₁, hmr₂]⟩

instance (i) : HasLogBound D u (D.g i) (ite u 11 10 * D.logB) := .of_mem_Icc _ _ (g_mem ..)

instance : HasLogBound D u D.gProd (ite u 22 20 * D.logB) := gProd.eq_1 D ▸ .of_mem_Icc

/-- If the real number F satisfies exp(l) ≤ F for some real l, so that F > 0, then the rounded
value N₁⌈F/N₁⌉ (`Data.roundUp`) lies in the closed interval [F, F + N₁]. -/
lemma roundUp_mem_Icc [D.HasLogLower F l] : ↑(D.roundUp F) ∈ Icc F (F + D.N₁) := by
  simp [roundUp]; grw [ceil_lt_add_one (HasLogBound.pos D).le, ← le_ceil]
  simp [mul_add, mul_div_cancel₀, ne]

instance : HasLogBound D u D.h₂ (40 * D.logX + ite u 25 0) := h₂.eq_1 D ▸ .of_mem_Icc

instance : HasLogBound D u D.h (40 * D.logX + ite u 27 0) := h.eq_1 D ▸ .of_mem_Icc

private lemma roundUp_exp_bounds (D : Data P) {L U F : ℝ}
    (hlo : exp L ≤ F) (hhi : F ≤ exp U) (hN : (D.N₁ : ℝ) ≤ exp U) :
    exp L ≤ (D.roundUp F : ℝ) ∧ (D.roundUp F : ℝ) ≤ exp (U + 1) := by
  letI : D.HasLogLower F L := ⟨hlo⟩
  have h := D.roundUp_mem_Icc (F := F) (l := L)
  exact ⟨hlo.trans h.1, h.2.trans (by
    rw [exp_add]
    have H := mul_le_mul_of_nonneg_left exp_one_gt_two.le (exp_pos U).le
    linarith only [hhi, hN, H])⟩

private lemma N₁_le_exp_twelve_logX (D : Data P) : (D.N₁ : ℝ) ≤ exp (12 * D.logX) := by
  have hT : HasLogBound D true (towerDeg D.s) (11 * D.logX + log D.logB / 5) := by
    simpa using (inferInstance : HasLogBound D true (towerDeg D.s)
      (11 * D.logX + ite true (log D.logB / 5) 0))
  have hTower : (towerDeg D.s : ℝ) ≤ exp (11 * D.logX + log D.logB / 5) := by
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hT.out
  have hP : HasLogUpper D P.c (log D.logB) := inferInstance
  have hPC : P.c ≤ exp (log D.logB) := (le_abs_self _).trans hP.out
  have hN : (P.N₀ : ℝ) ≤ exp (log D.logB) := (c_ge (P := P)).2.1.trans hPC
  rw [show (D.N₁ : ℝ) = (P.N₀ : ℝ) * (towerDeg D.s : ℝ) by simp [Parameters.N₁]]
  calc
    (P.N₀ : ℝ) * (towerDeg D.s : ℝ) ≤ exp (log D.logB) * exp (11 * D.logX + log D.logB / 5) :=
      mul_le_mul hN hTower (Nat.cast_nonneg _) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add]
      exact exp_le_exp.2 (by linarith only [D.scale.2.1, (logScales_pos D).1])

private lemma a_exp_bounds (D : Data P) :
    exp (D.logB + D.logX) ≤ (D.a : ℝ) ∧ (D.a : ℝ) ≤ exp (D.logB + D.logX + 1) := by
  have hₙ : (D.N₁ : ℝ) ≤ exp (D.logB + D.logX) :=
    (N₁_le_exp_twelve_logX D).trans (exp_le_exp.2
      (by linarith only [(logScales_pos D).1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hf : exp D.logX * exp D.logB = exp (D.logB + D.logX) := by
    rw [add_comm D.logB, exp_add]
  exact roundUp_exp_bounds D (L := D.logB + D.logX) (U := D.logB + D.logX)
    (by rw [hf]) (by rw [hf]) hₙ

instance : HasLogBound D u D.a (D.logB + D.logX + ite u 1 0) := ⟨by
  have h := a_exp_bounds D
  cases u
  · simpa using h.1
  · simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using h.2⟩

instance : HasLogBound D u D.b₁ (D.logB + ite u 2 (-2)) := ⟨by
  have ha := a_exp_bounds D
  have hlo : exp D.logB ≤ (D.a : ℝ) / D.x := by
    apply (le_div_iff₀ (exp_pos D.logX)).2
    rw [← exp_add]
    exact ha.1
  have hhi : (D.a : ℝ) / D.x ≤ exp (D.logB + 1) := by
    apply (div_le_iff₀ (exp_pos D.logX)).2
    rw [← exp_add]
    convert ha.2 using 2 <;> ring
  have hN : (D.N₁ : ℝ) ≤ exp (D.logB + 1) :=
    (N₁_le_exp_twelve_logX D).trans (exp_le_exp.2
      (by linarith only [(logScales_pos D).1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have H : exp D.logB ≤ (D.b₁ : ℝ) ∧
      (D.b₁ : ℝ) ≤ exp (D.logB + 1 + 1) := by
    simpa only [b₁] using roundUp_exp_bounds D hlo hhi hN
  cases u
  · change exp (D.logB - 2) ≤ (D.b₁ : ℝ)
    exact (exp_le_exp.2 (by linarith)).trans H.1
  · change |(D.b₁ : ℝ)| ≤ exp (D.logB + 2)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    rw [show D.logB + 2 = D.logB + 1 + 1 by ring]
    exact H.2⟩

instance : HasLogBound D u D.b₂ (D.logB - D.logX₁ + D.logX + ite u 2 0) := ⟨by
  let L := D.logB - D.logX₁ + D.logX
  have ha := a_exp_bounds D
  have hlo : exp L ≤ (D.a : ℝ) / D.x₁ := by
    apply (le_div_iff₀ (exp_pos D.logX₁)).2
    rw [← exp_add]
    convert ha.1 using 2 <;> dsimp [L] <;> ring
  have hhi : (D.a : ℝ) / D.x₁ ≤ exp (L + 1) := by
    apply (div_le_iff₀ (exp_pos D.logX₁)).2
    rw [← exp_add]
    convert ha.2 using 2 <;> dsimp [L] <;> ring
  have hN : (D.N₁ : ℝ) ≤ exp (L + 1) :=
    (N₁_le_exp_twelve_logX D).trans (exp_le_exp.2 (by
      dsimp [L]
      linarith only [(logScales_pos D).1, D.scale.2.2.1, D.scale.2.2.2.1]))
  have H : exp L ≤ (D.b₂ : ℝ) ∧ (D.b₂ : ℝ) ≤ exp (L + 1 + 1) := by
    simpa only [b₂] using roundUp_exp_bounds D hlo hhi hN
  cases u
  · change exp (L + 0) ≤ (D.b₂ : ℝ)
    simpa using H.1
  · change |(D.b₂ : ℝ)| ≤ exp (L + 2)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    rw [show L + 2 = L + 1 + 1 by ring]
    exact H.2⟩

instance {κ S} {v : κ → ℝ} [D.HasLogUpper #S l] [g : ∀ y, D.HasLogUpper (v y) l'] :
  D.HasLogUpper (∑ y ∈ S, v y) (l + l') :=
  hasLogUpper_of_abs_le (by simpa using norm_sum_le_of_le S (f := v) fun y _ ↦ (g y).1)

instance [D.HasLogUpper (|log F| + |log G|) l] : D.HasLogUpper (F * G).log l := by grind

instance [D.HasLogUpper (A * log F) l] : D.HasLogUpper (F ^ A).log l := by simpa

instance [D.HasLogUpper (A * .log A) l] : D.HasLogUpper (log A !) l :=
  hasLogUpper_of_le_of_nonneg (by grw [factorial_le_pow, cast_pow])

lemma hundred_mul_m_le_k : 100 * D.m ≤ D.k := by
  have hc : (64 : ℝ) ≤ P.c := (c_ge (P := P)).1
  have hx : 10000 ≤ D.logX := by linarith only [hc, D.scale.1, D.scale.2.1]
  have h₀ : (202 : ℝ) ≤ exp 202 := by linarith only [add_one_le_exp (202 : ℝ)]
  have h₁ : exp (202 + D.logX / 2) ≤ exp (5 * D.logX) :=
    exp_le_exp.2 (by linarith only [hx])
  rw [exp_add] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₀ (exp_pos (D.logX / 2)).le
  have hr : (101 : ℝ) * D.m ≤ D.r := by linarith only [D.m_mem.2, D.r_mem.1, h₁, h₂]
  have hn : 101 * D.m ≤ D.r := by exact_mod_cast hr
  have h := D.r_add
  omega

@[simp] lemma k_pos : 0 < D.k := by
  have := D.hundred_mul_m_le_k
  have := D.le_m
  omega

lemma n_mono : Monotone D.n := mul_left_mono.const_add _

lemma k_even : Even D.k := by grind

attribute [grind] t h w

lemma t_odd : Odd D.t := by grind

lemma r_add_six_le_t : D.r + 6 ≤ D.t := by grind [D.r_pow]

/-- The number k + t + 1 is at most the half-gap h₂ = r⁸. -/
lemma k_add_t_add_one_le_h₂ : D.k + D.t + 1 ≤ D.h₂ := by
  have hm : (D.m : ℝ) ≤ D.r :=
    (m_le_half_r D).trans (by linarith only [(Nat.cast_nonneg D.r : (0 : ℝ) ≤ D.r)])
  have hr : 10000 ≤ D.r := D.le_m.trans (by exact_mod_cast hm)
  have hk := D.k_le_r
  change D.k + 5 * D.r + 1 ≤ D.r ^ 8
  calc
    _ ≤ 7 * D.r := by omega
    _ ≤ D.r * D.r := Nat.mul_le_mul_right _ (by omega)
    _ = D.r ^ 2 := by ring
    _ ≤ D.r ^ 8 := Nat.pow_le_pow_right (by omega : 0 < D.r) (by decide)

attribute [grind! .] k_add_t_add_one_le_h₂ k_pos hundred_mul_m_le_k k_even t_odd k_le_r
  r_add_six_le_t
