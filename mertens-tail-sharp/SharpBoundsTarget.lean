import MertensTailProof

namespace SharpBounds
def MertensTailCubicCoeffAt (C B : ℝ) (S : ℝ → ℝ) : Prop :=
  0 < C ∧ ∀ x : ℝ, 2 * Real.exp 1 ≤ x →
    |S x - Real.log (Real.log x) - B| ≤ C / (Real.log x) ^ 3
end SharpBounds

namespace SharpBounds
open JacobsthalFormal JacobsthalFormal.V8Transfer

/-- The actual cubic-tail coefficient in the EulerCellRH theorem. -/
noncomputable abbrev coefficient : ℝ := 9 * CSharp

/-- The paper's cap on its Perron constant. -/
theorem cSharp_upper : CSharp ≤ (118 / 100 : ℝ) * 10 ^ 55 :=
  CSharp_upper

/-- The corresponding cap on the coefficient of the cubic Mertens tail. -/
theorem coefficient_upper : coefficient ≤ (10616958 / 1000000 : ℝ) * 10 ^ 55 := by
  unfold coefficient
  linarith only [CSharp_upper_precise]

/-- The inclusive reciprocal-prime sum and the prime Mertens constant. -/
theorem tail_for_original_sum :
    MertensTailCubicCoeffAt coefficient mertensPrimeConstant supportPrimeHarmonic := by
  refine ⟨mul_pos (by norm_num) CSharp_pos, ?_⟩
  intro x hx
  rw [sub_sub]
  exact harmonic_CSharp_unconditional hx

end SharpBounds

#print axioms SharpBounds.tail_for_original_sum

namespace SharpBounds

/-- Explicit cubic-log Mertens reciprocal-prime tail constant C for all x ≥ 2e, with unique limit M pinned via Filter.Tendsto. -/
def MertensTailCubicCoeff (C : ℝ) : Prop :=
  0 < C ∧ ∃ B : ℝ,
    Filter.Tendsto (fun N : ℕ => (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log (N : ℝ)))
      Filter.atTop (nhds B) ∧
    ∀ x : ℝ, 2 * Real.exp 1 ≤ x →
      |(∑ p ∈ (Finset.Icc 2 (Nat.floor x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) - B| ≤
        C / (Real.log x) ^ 3

end SharpBounds

private theorem intervalSumFromTwo (n : ℕ) (f : ℕ → ℝ) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    (∑ p ∈ Finset.Icc 0 n, f p) = ∑ p ∈ Finset.Icc 2 n, f p := by
  symm
  apply Finset.sum_subset
  · intro p hp
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le p, (Finset.mem_Icc.mp hp).2⟩
  · intro p hp hnot
    have hle := (Finset.mem_Icc.mp hp).2
    have hp2 : p < 2 := by
      by_contra! h
      exact hnot (Finset.mem_Icc.mpr ⟨h, hle⟩)
    interval_cases p <;> assumption

open JacobsthalFormal JacobsthalFormal.V8Transfer Filter

private theorem harmonic_eq_locked (x : ℝ) : supportPrimeHarmonic x =
    ∑ p ∈ (Finset.Icc 2 (Nat.floor x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  unfold supportPrimeHarmonic supportCumulative
  simp only [Finset.sum_filter, supportPrimeReciprocal]
  exact intervalSumFromTwo _ _ (by norm_num) (by norm_num)

theorem SharpBounds.target_bound : SharpBounds.MertensTailCubicCoeff (1.0616958e56 : ℝ) := by
  refine ⟨by norm_num, mertensPrimeConstant, ?_, ?_⟩
  · have h := mertensPrimeConstant_harmonic_tendsto.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    change Tendsto (fun N : ℕ => supportPrimeHarmonic (N : ℝ) -
      Real.log (Real.log (N : ℝ))) atTop (nhds mertensPrimeConstant) at h
    simpa only [harmonic_eq_locked, Nat.floor_natCast] using h
  · intro x hx
    rw [← harmonic_eq_locked]
    obtain ⟨_, h⟩ := SharpBounds.tail_for_original_sum
    have hlog : 0 < Real.log x := Real.log_pos (by
      have h := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
      linarith)
    apply (h x hx).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact SharpBounds.coefficient_upper.trans (by norm_num)

#print axioms SharpBounds.target_bound
