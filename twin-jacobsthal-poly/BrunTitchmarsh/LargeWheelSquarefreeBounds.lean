import BrunTitchmarsh.LargeWheelSquarefreeCertificates

/-! Optimal squarefree-count error coefficients at wheels 2310 and 30030,
with the finite and analytic ranges meeting at explicit inclusive endpoints. -/
namespace BrunTitchmarsh

theorem realError_abs_le_half_rho {M : ℕ} (hM : 2 ≤ M) {X : ℝ} (hX : 0 ≤ X) :
    |realError M X| ≤ wheelRhoReal M/2 := by
  have h := realError_sharp_bounds hM hX
  exact abs_le.mpr ⟨by linarith [h.1],h.2⟩

theorem squarefreeCount_2310_error_ge_1600 {X : ℝ} (hX : 1600 ≤ X) :
    |squarefreeCount 2310 X-squarefreeDensity 2310*X| ≤
      (1-squarefreeDensity 2310)*Real.sqrt X := by
  have h := squarefreeCount_error_above_cutoff (by norm_num : (2310 : ℕ) ≠ 0)
    (by norm_num : (0 : ℝ) ≤ 194/77) (by norm_num : (0 : ℝ) < 40)
    (fun t ht => by
      have he := realError_abs_le_half_rho (by norm_num : 2 ≤ (2310 : ℕ)) ht
      norm_num [discrepancyTable_2310.2.2] at he ⊢
      exact he)
    (by norm_num; exact hX)
  norm_num [discrepancyTable_2310.1] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg X)
  linarith [squarefreeDensity_2310_bounds.2]

theorem squarefreeCount_30030_error_ge_22500 {X : ℝ} (hX : 22500 ≤ X) :
    |squarefreeCount 30030 X-squarefreeDensity 30030*X| ≤
      (1-squarefreeDensity 30030)*Real.sqrt X := by
  have h := squarefreeCount_error_above_cutoff (by norm_num : (30030 : ℕ) ≠ 0)
    (by norm_num : (0 : ℝ) ≤ 3551/1001) (by norm_num : (0 : ℝ) < 150)
    (fun t ht => by
      have he := realError_abs_le_half_rho (by norm_num : 2 ≤ (30030 : ℕ)) ht
      norm_num [discrepancyTable_30030.2.2] at he ⊢
      exact he)
    (by norm_num; exact hX)
  norm_num [discrepancyTable_30030.1] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg X)
  linarith [squarefreeDensity_30030_bounds.2]

theorem squarefreeCount_2310_error_optimal {X : ℝ} (hX : 1 ≤ X) :
    |squarefreeCount 2310 X-squarefreeDensity 2310*X| ≤
      (1-squarefreeDensity 2310)*Real.sqrt X := by
  by_cases hL : X < 1600
  · exact squarefreeCount_error_of_jump_certificate (L := 1600)
      (by linarith [squarefreeDensity_2310_bounds.2])
      (fun _ hn hcut => squarefree_2310_jump_bounds hn hcut) hX (by simpa using hL)
  · exact squarefreeCount_2310_error_ge_1600 (le_of_not_gt hL)

theorem squarefreeCount_30030_error_optimal {X : ℝ} (hX : 1 ≤ X) :
    |squarefreeCount 30030 X-squarefreeDensity 30030*X| ≤
      (1-squarefreeDensity 30030)*Real.sqrt X := by
  by_cases hL : X < 22500
  · exact squarefreeCount_error_of_jump_certificate (L := 22500)
      (by linarith [squarefreeDensity_30030_bounds.2])
      (fun _ hn hcut => squarefree_30030_jump_bounds hn hcut) hX (by simpa using hL)
  · exact squarefreeCount_30030_error_ge_22500 (le_of_not_gt hL)

/-- Attainment at X=1 makes the candidate coefficient optimal. -/
theorem squarefreeCount_error_constant_iff_of_optimal {M : ℕ}
    (hA : squarefreeDensity M ≤ 1)
    (hbound : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X-squarefreeDensity M*X| ≤
      (1-squarefreeDensity M)*Real.sqrt X) (κ : ℝ) :
    (∀ X : ℝ, 1 ≤ X → |squarefreeCount M X-squarefreeDensity M*X| ≤
      κ*Real.sqrt X) ↔ 1-squarefreeDensity M ≤ κ := by
  constructor
  · intro h
    have h1 := h 1 (by norm_num)
    have hc : squarefreeCount M 1 = 1 := by
      simpa only [squarefreeCount, Nat.floor_one, Nat.cast_one] using
        congrArg (fun n : ℕ => (n : ℝ)) (sieveSupport_card_one M)
    rw [hc, mul_one, Real.sqrt_one, mul_one, abs_of_nonneg (by linarith)] at h1
    exact h1
  · intro h X hX
    exact (hbound X hX).trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg X))

theorem squarefreeCount_2310_error_constant_iff (κ : ℝ) :
    (∀ X : ℝ, 1 ≤ X → |squarefreeCount 2310 X-squarefreeDensity 2310*X| ≤
      κ*Real.sqrt X) ↔ 1-squarefreeDensity 2310 ≤ κ :=
  squarefreeCount_error_constant_iff_of_optimal (by linarith [squarefreeDensity_2310_bounds.2])
    (fun _ hX => squarefreeCount_2310_error_optimal hX) κ

theorem squarefreeCount_30030_error_constant_iff (κ : ℝ) :
    (∀ X : ℝ, 1 ≤ X → |squarefreeCount 30030 X-squarefreeDensity 30030*X| ≤
      κ*Real.sqrt X) ↔ 1-squarefreeDensity 30030 ≤ κ :=
  squarefreeCount_error_constant_iff_of_optimal (by linarith [squarefreeDensity_30030_bounds.2])
    (fun _ hX => squarefreeCount_30030_error_optimal hX) κ

end BrunTitchmarsh
