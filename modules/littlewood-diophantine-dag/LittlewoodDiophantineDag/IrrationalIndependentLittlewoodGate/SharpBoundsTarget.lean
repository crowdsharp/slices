import LittlewoodDiophantineDag.Specs

open scoped Classical

namespace LittlewoodDiophantineDag.IrrationalIndependentLittlewoodGate


theorem irrational_indep_littlewood_gate_ok : LittlewoodDiophantineDag.Specs.IrrationalIndependentLittlewoodGateSpec := by

  intro rat approx affine frontier α β ε hε
  by_cases hr : ∃ (p : ℤ) (q : ℕ), 1 ≤ q ∧
      ((q : ℝ) * α = (p : ℝ) ∨ (q : ℝ) * β = (p : ℝ))
  · exact rat α β ε hε hr
  by_cases ha : ∃ m k : ℤ, β = (m : ℝ) * α + (k : ℝ)
  · obtain ⟨m,k,rfl⟩ := ha
    exact affine approx α m k ε hε
  · exact frontier α β ε hε hr ha


end LittlewoodDiophantineDag.IrrationalIndependentLittlewoodGate
