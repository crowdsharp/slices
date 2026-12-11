import New.Data.Magnitudes

/-! Set-up for this proof: size bookkeeping for the data of this proof.

This file: Size comparisons among nominal weights and weights of the lifts. -/

open Real Set

namespace Data

variable {P} (D : Data P) {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ)
attribute [local simp] w nominalWeight b₁ b₂

private lemma logX_large (D : Data P) : 10000 ≤ D.logX := by
  linarith only [(c_ge (P := P)).1, D.scale.1, D.scale.2.1]

private lemma a_bounds (D : Data P) :
    exp (D.logB + D.logX) ≤ (D.a : ℝ) ∧ (D.a : ℝ) ≤ exp (D.logB + D.logX + 1) := by
  have hlo : HasLogBound D false D.a (D.logB + D.logX + ite false 1 0) := inferInstance
  have hhi : HasLogBound D true D.a (D.logB + D.logX + ite true 1 0) := inferInstance
  exact ⟨by simpa using hlo.out, by
    simpa [abs_of_nonneg (Nat.cast_nonneg D.a : (0 : ℝ) ≤ D.a)] using hhi.out⟩

private lemma N₁_bound (D : Data P) : (D.N₁ : ℝ) ≤ exp (12 * D.logX) := by
  have hT : HasLogBound D true (towerDeg D.s)
      (11 * D.logX + ite true (log D.logB / 5) 0) := inferInstance
  have hTower : (towerDeg D.s : ℝ) ≤ exp (11 * D.logX + log D.logB / 5) := by
    simpa [abs_of_nonneg (Nat.cast_nonneg (n := towerDeg D.s) (α := ℝ))] using hT.out
  have hP : HasLogUpper D P.c (log D.logB) := inferInstance
  have hN : (P.N₀ : ℝ) ≤ exp (log D.logB) :=
    (c_ge (P := P)).2.1.trans ((le_abs_self _).trans hP.out)
  rw [show (D.N₁ : ℝ) = (P.N₀ : ℝ) * (towerDeg D.s : ℝ) by simp]
  calc
    _ ≤ exp (log D.logB) * exp (11 * D.logX + log D.logB / 5) :=
      mul_le_mul hN hTower (Nat.cast_nonneg _) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add]
      exact exp_le_exp.2 (by linarith only [D.scale.2.1, logX_large D])

lemma nominalWeight_mem_Icc :
  D.nominalWeight σ ∈ Icc (D.a / D.x₁) (D.a / D.x) := by
  have hX : D.x ≤ D.x₁ :=
    exp_le_exp.2 (by linarith only [logX_large D, D.scale.2.2.1])
  have hDiv : (D.a : ℝ) / D.x₁ ≤ (D.a : ℝ) / D.x :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (exp_pos _) hX
  simp only [nominalWeight, mem_Icc]
  split <;> simp [hDiv]

instance {u} : D.HasLogBound u (D.nominalWeight σ) (D.logB + ite u 1 (-D.logX₁)) := ⟨by
  have ha := a_bounds D
  have hw := nominalWeight_mem_Icc D σ
  cases u
  · change exp (D.logB + -D.logX₁) ≤ D.nominalWeight σ
    rw [← sub_eq_add_neg, exp_sub]
    exact (div_le_div_of_nonneg_right
      ((exp_le_exp.2 (by linarith only [logX_large D])).trans ha.1)
      (exp_pos _).le).trans hw.1
  · change |D.nominalWeight σ| ≤ exp (D.logB + 1)
    have hp : 0 ≤ D.nominalWeight σ := le_trans (by positivity) hw.1
    rw [abs_of_nonneg hp]
    refine hw.2.trans ((div_le_iff₀ (exp_pos D.logX)).2 ?_)
    rw [← exp_add]
    convert ha.2 using 2 <;> ring⟩

@[simp, bound] lemma nominalWeight_nonneg : 0 ≤ D.nominalWeight σ := (HasLogBound.pos D).le

/-- At every infinite place σ of E, the nominal weight w(σ) = `Data.nominalWeight` σ satisfies w(σ)
+ x⁴² ≤ 2b. -/
lemma nominalWeight_add_le : D.nominalWeight σ + D.x ^ 42 ≤ 2 * D.b := by
  have ha : (D.a : ℝ) ≤ D.x * D.b + D.N₁ := D.roundUp_mem_Icc.2
  have hx : 1 ≤ D.x := exp_zero ▸ exp_le_exp.2 (by linarith only [logX_large D])
  have hN : (D.N₁ : ℝ) / D.x ≤ exp (42 * D.logX) :=
    (div_le_self (Nat.cast_nonneg _) hx).trans ((N₁_bound D).trans
      (exp_le_exp.2 (by linarith only [logX_large D])))
  have hb : 2 * exp (42 * D.logX) ≤ D.b := by
    have h := mul_le_mul_of_nonneg_right exp_one_gt_two.le (exp_pos (42 * D.logX)).le
    rw [← exp_add] at h
    exact h.trans (exp_le_exp.2 (by
      linarith only [logX_large D, D.scale.2.2.1, D.scale.2.2.2.1]))
  have hw := (nominalWeight_mem_Icc D σ).2.trans
    (div_le_div_of_nonneg_right ha (exp_pos _).le)
  rw [add_div, mul_div_cancel_left₀ _ (exp_pos D.logX).ne'] at hw
  rw [← exp_nat_mul]
  norm_num
  change D.nominalWeight σ + exp (42 * D.logX) ≤ 2 * D.b
  linarith only [hw, hb, hN]

lemma nominalWeight_le_w_sub j σ : D.nominalWeight σ ≤
  D.w j σ - D.h₂ := by simp; split <;> grw [← D.roundUp_mem_Icc.1] <;> bound

include hj

/-- For j ≤ 2m and every infinite place σ of E, the weight w_j(σ) exceeds the nominal weight
w(σ) by at most x^42. -/
lemma w_le_nominalWeight_add : D.w j σ ≤ D.nominalWeight σ + D.x ^ 42 := by
  have hN := N₁_bound D
  have hH : HasLogBound D true D.h (40 * D.logX + ite true 27 0) := inferInstance
  have h₂H : HasLogBound D true D.h₂ (40 * D.logX + ite true 25 0) := inferInstance
  have hh : (D.h : ℝ) ≤ exp (40 * D.logX + 27) := by
    simpa [abs_of_nonneg (Nat.cast_nonneg D.h : (0 : ℝ) ≤ D.h)] using hH.out
  have hh₂ : (D.h₂ : ℝ) ≤ exp (41 * D.logX) := by
    have he : (D.h₂ : ℝ) ≤ exp (40 * D.logX + 25) := by
      simpa [abs_of_nonneg (Nat.cast_nonneg D.h₂ : (0 : ℝ) ≤ D.h₂)] using h₂H.out
    exact he.trans (exp_le_exp.2 (by linarith only [logX_large D]))
  have hjR : (j : ℝ) ≤ 2 * (D.m : ℝ) := by exact_mod_cast hj
  have hjH : (j : ℝ) * D.h ≤ exp (41 * D.logX) := by
    have hJ : (j : ℝ) ≤ 4 * exp (D.logX / 2) := by linarith only [hjR, D.m_mem.2]
    have h₄ : (4 : ℝ) ≤ exp 4 := by linarith only [add_one_le_exp (4 : ℝ)]
    calc
      _ ≤ (4 * exp (D.logX / 2)) * exp (40 * D.logX + 27) :=
        mul_le_mul hJ hh (Nat.cast_nonneg _) (by positivity)
      _ ≤ (exp 4 * exp (D.logX / 2)) * exp (40 * D.logX + 27) := by
        gcongr
      _ ≤ _ := by
        rw [← exp_add, ← exp_add]
        exact exp_le_exp.2 (by linarith only [logX_large D])
  have hN' : (D.N₁ : ℝ) ≤ exp (41 * D.logX) :=
    hN.trans (exp_le_exp.2 (by linarith only [logX_large D]))
  have hsum : (D.N₁ : ℝ) + (j : ℝ) * D.h + D.h₂ ≤ exp (42 * D.logX) := by
    have h₃ : (3 : ℝ) ≤ exp D.logX := by linarith only [logX_large D, add_one_le_exp D.logX]
    have H := mul_le_mul_of_nonneg_right h₃ (exp_pos (41 * D.logX)).le
    rw [← exp_add] at H
    rw [show D.logX + 41 * D.logX = 42 * D.logX by ring] at H
    linarith only [hN', hjH, hh₂, H]
  simp only [w, nominalWeight, Nat.cast_add, Nat.cast_mul]
  split_ifs
  · have hr : (D.b₁ : ℝ) ≤ (D.a : ℝ) / D.x + D.N₁ := D.roundUp_mem_Icc.2
    rw [← exp_nat_mul]
    change (D.b₁ : ℝ) + (j : ℝ) * D.h + D.h₂ ≤ (D.a : ℝ) / D.x + exp (42 * D.logX)
    linarith only [hr, hsum]
  · have hr : (D.b₂ : ℝ) ≤ (D.a : ℝ) / D.x₁ + D.N₁ := D.roundUp_mem_Icc.2
    rw [← exp_nat_mul]
    change (D.b₂ : ℝ) + (j : ℝ) * D.h + D.h₂ ≤ (D.a : ℝ) / D.x₁ + exp (42 * D.logX)
    linarith only [hr, hsum]

/-- For j ≤ 2m and every infinite place σ of E, the weight w_j(σ) is at most 2b. -/
lemma w_le_two_mul_b :
  D.w j σ ≤ 2 * D.b := by grw [w_le_nominalWeight_add _ hj, nominalWeight_add_le]

instance : D.HasLogUpper (D.w 0 σ) (2 + D.logB) :=
  hasLogUpper_of_le_of_nonneg (D.w_le_two_mul_b bot_le _)

instance {l} [D.HasLogLower (D.nominalWeight σ) l] :
  D.HasLogLower (D.w j σ) l := by grind [HasLogBound, D.nominalWeight_le_w_sub j σ]

/-- For j ≤ 2m and every infinite place σ of E, log w_j(σ) ≤ log w(σ) + 1/x, where w_j is the j-th
weight and w = `Data.nominalWeight` is the nominal weight. -/
lemma log_w_le : log (D.w j σ) ≤ log (D.nominalWeight σ) + D.x⁻¹ := by
  have hw : 0 < (D.w j σ : ℝ) := HasLogBound.pos D
  have hn : 0 < D.nominalWeight σ := HasLogBound.pos D
  have hb : exp (43 * D.logX) ≤ D.nominalWeight σ := by
    have h : HasLogBound D false (D.nominalWeight σ)
        (D.logB + ite false 1 (-D.logX₁)) := inferInstance
    have hlo : exp (D.logB - D.logX₁) ≤ D.nominalWeight σ := by
      simpa [sub_eq_add_neg] using h.out
    exact (exp_le_exp.2 (by linarith only [logX_large D, D.scale.2.2.1, D.scale.2.2.2.1])).trans hlo
  apply (log_le_iff_le_exp hw).2
  rw [exp_add, exp_log hn]
  refine (D.w_le_nominalWeight_add hj σ).trans ?_
  have hx : D.x ^ 42 ≤ D.nominalWeight σ * D.x⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (exp_pos D.logX)).2
    rw [← exp_nat_mul, ← exp_add]
    convert hb using 2 <;> norm_num <;> ring
  have H := mul_le_mul_of_nonneg_left (add_one_le_exp D.x⁻¹) hn.le
  rw [mul_add, mul_one] at H
  linarith only [hx, H]

end Data
