import BrunTitchmarsh.TwinSharpObstruction

/-! Well-defined real infima, unconditional upper obstructions, and conditional
assembly rules. The candidate global upper inequalities are not assumed in the
unconditional results and are explicit hypotheses of the assembly rules. -/
namespace BrunTitchmarsh
open Filter Topology

def effectiveShiftValues (x₀ : ℝ) : Set ℝ :=
  {c | ∃ x y : ℝ, 0 < x ∧ x₀ ≤ x ∧ 1 < y ∧ c = primeEffectiveShift x y}

noncomputable def sharpShiftInfimum (x₀ : ℝ) : ℝ := sInf (effectiveShiftValues x₀)

theorem globalSharpConstant_le_two : globalSharpConstant ≤ 2 := by
  have h2 := log_two_lower
  have h5 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 5)
  unfold globalSharpConstant
  linarith

theorem twinSharpConstant_le_two : twinSharpConstant ≤ 2 := by
  have h := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  unfold twinSharpConstant
  linarith

theorem primeEffectiveShift_gt_of_bound {x y C : ℝ} (hy : 1 < y)
    (hC0 : 0 ≤ C) (hC2 : C ≤ 2)
    (hbound : intervalPrimeCount x y < 2 * y / (Real.log y + C)) :
    C < primeEffectiveShift x y := by
  by_cases hp : intervalPrimeCount x y ≤ 1
  · unfold primeEffectiveShift
    rw [max_eq_left hp, div_one]
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
    linarith
  · have hp1 : 1 < intervalPrimeCount x y := lt_of_not_ge hp
    have hp0 : 0 < intervalPrimeCount x y := by linarith
    have hD : 0 < Real.log y + C := by have := Real.log_pos hy; linarith
    have hm := (lt_div_iff₀ hD).mp hbound
    have hr : Real.log y + C < 2 * y / intervalPrimeCount x y :=
      (lt_div_iff₀ hp0).mpr (by nlinarith)
    unfold primeEffectiveShift
    rw [max_eq_right hp1.le]
    linarith

theorem effectiveShiftValues_nonempty (x₀ : ℝ) : (effectiveShiftValues x₀).Nonempty := by
  refine ⟨primeEffectiveShift (max x₀ 1) 2, max x₀ 1, 2, ?_, le_max_left _ _, by norm_num, rfl⟩
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)

/-- The established asymptotic theorem bounds the large-y part from below;
the finite-y part is bounded below by -log Y independently of the prime count. -/
theorem effectiveShiftValues_bddBelow (x₀ : ℝ) : BddBelow (effectiveShiftValues x₀) := by
  have hC : (0 : ℝ) < selbergAsymptoticShift210 := by
    have h := selbergAsymptoticShift210_lower
    linarith
  obtain ⟨Y, hY1, hY⟩ := exists_uniform_primeCounting_threshold210 hC
  have hlogY := Real.log_nonneg hY1
  refine ⟨-Real.log Y, ?_⟩
  rintro c ⟨x, y, _, _, hy, rfl⟩
  by_cases hsmall : y ≤ Y
  · have hlog := Real.log_le_log (by linarith : 0 < y) hsmall
    have hmax : 0 < max 1 (intervalPrimeCount x y) :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
    have hn : 0 ≤ 2 * y / max 1 (intervalPrimeCount x y) :=
      div_nonneg (by linarith) hmax.le
    unfold primeEffectiveShift
    linarith
  · have hs := primeEffectiveShift_gt_of_bound hy (by norm_num : (0 : ℝ) ≤ 0)
      (by norm_num : (0 : ℝ) ≤ 2) (hY y (le_of_not_ge hsmall) x)
    linarith

theorem global_shift_infimum_le_candidate : sharpShiftInfimum 0 ≤ globalSharpConstant := by
  apply ge_of_tendsto tendsto_four_prime_effectiveShift
  apply Eventually.of_forall
  intro n
  have hx := clusterOrigin_pos (by norm_num : 2 ≤ 2) n
  exact csInf_le (effectiveShiftValues_bddBelow 0)
    ⟨clusterOrigin 2 n, clusterLength 2 7 n, hx, hx.le,
      clusterLength_gt_one (by norm_num : 2 < 7) n, rfl⟩

theorem shifted_infimum_le_twin_candidate {p : ℕ} {x₀ : ℝ}
    (hp : p.Prime) (hp2 : (p + 2).Prime) (hx₀ : x₀ < p) :
    sharpShiftInfimum x₀ ≤ twinSharpConstant := by
  apply ge_of_tendsto (tendsto_twin_effectiveShift hp hp2)
  filter_upwards [(tendsto_clusterOrigin p).eventually (eventually_gt_nhds hx₀)] with n hn
  exact csInf_le (effectiveShiftValues_bddBelow x₀)
    ⟨clusterOrigin p n, clusterLength p (p + 2) n, clusterOrigin_pos hp.two_le n, hn.le,
      clusterLength_gt_one (by omega : p < p + 2) n, rfl⟩

theorem shifted13_infimum_le_candidate : sharpShiftInfimum 13 ≤ twinSharpConstant :=
  shifted_infimum_le_twin_candidate (p := 17) (by decide) (by decide) (by norm_num)

theorem le_shift_infimum_of_uniform_bound {x₀ C : ℝ} (hC0 : 0 ≤ C) (hC2 : C ≤ 2)
    (hbound : ∀ x y : ℝ, 0 < x → x₀ ≤ x → 1 < y →
      intervalPrimeCount x y < 2 * y / (Real.log y + C)) : C ≤ sharpShiftInfimum x₀ := by
  apply le_csInf (effectiveShiftValues_nonempty x₀)
  rintro c ⟨x, y, hx, hx₀, hy, rfl⟩
  exact (primeEffectiveShift_gt_of_bound hy hC0 hC2 (hbound x y hx hx₀ hy)).le

theorem global_infimum_eq_of_candidate_bound
    (hbound : ∀ x y : ℝ, 0 < x → 1 < y →
      intervalPrimeCount x y < 2 * y / (Real.log y + globalSharpConstant)) :
    sharpShiftInfimum 0 = globalSharpConstant := by
  apply le_antisymm global_shift_infimum_le_candidate
  exact le_shift_infimum_of_uniform_bound globalSharpConstant_pos.le globalSharpConstant_le_two
    (fun x y hx _ hy => hbound x y hx hy)

theorem shifted_infimum_eq_of_twin_bound {p : ℕ} {x₀ : ℝ}
    (hp : p.Prime) (hp2 : (p + 2).Prime) (hx₀ : x₀ < p)
    (hbound : ∀ x y : ℝ, 0 < x → x₀ ≤ x → 1 < y →
      intervalPrimeCount x y < 2 * y / (Real.log y + twinSharpConstant)) :
    sharpShiftInfimum x₀ = twinSharpConstant := by
  apply le_antisymm (shifted_infimum_le_twin_candidate hp hp2 hx₀)
  exact le_shift_infimum_of_uniform_bound twinSharpConstant_pos.le twinSharpConstant_le_two hbound

theorem shifted13_infimum_eq_of_candidate_bound
    (hbound : ∀ x y : ℝ, 13 ≤ x → 1 < y →
      intervalPrimeCount x y < 2 * y / (Real.log y + twinSharpConstant)) :
    sharpShiftInfimum 13 = twinSharpConstant := by
  apply shifted_infimum_eq_of_twin_bound (p := 17) (by decide) (by decide) (by norm_num)
  exact fun x y _ hx hy => hbound x y hx hy

end BrunTitchmarsh
