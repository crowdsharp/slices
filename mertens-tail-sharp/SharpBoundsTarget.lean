import MertensTailProof

namespace SharpBounds
def MertensTailCubicCoeff (C B : ℝ) (S : ℝ → ℝ) : Prop :=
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
theorem target_bound :
    MertensTailCubicCoeff coefficient mertensPrimeConstant supportPrimeHarmonic := by
  refine ⟨mul_pos (by norm_num) CSharp_pos, ?_⟩
  intro x hx
  rw [sub_sub]
  exact harmonic_CSharp_unconditional hx

end SharpBounds

#print axioms SharpBounds.target_bound
