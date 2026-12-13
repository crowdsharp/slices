import WeylExpSumsDag.Specs

open scoped Classical

namespace WeylExpSumsDag.DegreeThreePlusDecouplingWeylGate


theorem deg3_decoupling_weyl_gate_ok : WeylExpSumsDag.Specs.DegreeThreePlusDecouplingWeylGateSpec := by
  intro trivial large quadratic higher k ε hk hε
  by_cases hbig : ((k * (k + 1) : ℕ) : ℝ) ≤ ε
  · exact ⟨1, zero_lt_one, large trivial k ε hk hbig⟩
  · by_cases hk₂ : k = 2
    · subst k
      exact quadratic ε hε
    · exact higher k ε (by omega) hε (lt_of_not_ge hbig)

end WeylExpSumsDag.DegreeThreePlusDecouplingWeylGate
