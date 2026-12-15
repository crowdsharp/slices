import EffectiveBakerTwoLogsDag.Specs

open EffectiveBakerTwoLogsDag.Specs

namespace EffectiveBakerTwoLogsDag.CoarseAndDependentGapAdapter

theorem coarse_dependent_gap_ok : CoarseAndDependentGapAdapterSpec := by
  intro a1 a2 b1 b2 ha1 ha2 _ _ hne hcases
  dsimp only
  let h1 : ℝ := max (Real.log (a1 : ℝ)) 1
  let h2 : ℝ := max (Real.log (a2 : ℝ)) 1
  let H : ℝ := max (Real.log ((b1 : ℝ) / h2 + (b2 : ℝ) / h1) + 0.14) 21
  change Real.exp (-25 * h1 * h2 * H ^ 2) ≤ _
  have hh1 : 1 ≤ h1 := le_max_right _ _
  have hh2 : 1 ≤ h2 := le_max_right _ _
  have hH : 21 ≤ H := le_max_right _ _
  have hHsq : 1 ≤ H ^ 2 := by nlinarith
  have hp12 : 1 ≤ h1 * h2 := by
    simpa only [one_mul] using
      (mul_le_mul hh1 hh2 (by norm_num : (0 : ℝ) ≤ 1) (by linarith) :
        (1 : ℝ) * 1 ≤ h1 * h2)
  have hp : 1 ≤ h1 * h2 * H ^ 2 := by
    simpa only [one_mul] using
      (mul_le_mul hp12 hHsq (by norm_num : (0 : ℝ) ≤ 1) (by linarith) :
        (1 : ℝ) * 1 ≤ h1 * h2 * H ^ 2)
  have hlog_upper : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  have hexp : Real.exp (-25 * h1 * h2 * H ^ 2) ≤ (1 / 2 : ℝ) := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  refine hexp.trans ?_
  rcases hcases with hlarge | ⟨a, r1, r2, ha, _, _, h1a, h2a⟩
  · exact hlarge
  subst a1
  subst a2
  have hexponents : r1 * b1 ≠ r2 * b2 := by
    intro heq
    apply hne
    simp only [← pow_mul, heq]
  have hlog_lower : (1 / 2 : ℝ) ≤ Real.log (a : ℝ) := by
    have htwo : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    calc
      (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
        norm_num at h ⊢
        linarith
      _ ≤ _ := Real.log_le_log (by norm_num) htwo
  have hint : (1 : ℝ) ≤ |((r2 * b2 : ℕ) : ℝ) - ((r1 * b1 : ℕ) : ℝ)| := by
    rcases lt_or_gt_of_ne hexponents with hlt | hlt
    · have h : ((r1 * b1 : ℕ) : ℝ) + 1 ≤ ((r2 * b2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      exact (le_abs.mpr (Or.inl (by linarith)))
    · have h : ((r2 * b2 : ℕ) : ℝ) + 1 ≤ ((r1 * b1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      exact (le_abs.mpr (Or.inr (by linarith)))
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  have hfactor : (b2 : ℝ) * ((r2 : ℝ) * Real.log (a : ℝ)) -
      (b1 : ℝ) * ((r1 : ℝ) * Real.log (a : ℝ)) =
      (((r2 * b2 : ℕ) : ℝ) - ((r1 * b1 : ℕ) : ℝ)) * Real.log (a : ℝ) := by
    push_cast
    ring
  rw [hfactor, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.log (a : ℝ))]
  calc
    (1 / 2 : ℝ) ≤ 1 * Real.log (a : ℝ) := by simpa using hlog_lower
    _ ≤ _ := mul_le_mul_of_nonneg_right hint (by linarith)

#print axioms coarse_dependent_gap_ok

end EffectiveBakerTwoLogsDag.CoarseAndDependentGapAdapter
