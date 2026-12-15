import CflLaxStabilityDag.Specs

open scoped Classical

namespace CflLaxStabilityDag.ReductionGate


theorem reduction_gate_ok : CflLaxStabilityDag.Specs.ReductionGateSpec := by
  intro stable unstable minkowski
  constructor
  · intro m r hm hr
    constructor
    · intro h
      by_contra! hlt
      obtain ⟨u, i, hu, hbad⟩ := unstable m r hm hlt
      exact (not_lt_of_ge (h u 1 zero_le_one hu i)) hbad
    · exact stable m r hm hr
  · intro N S e τ δ _ hS hzero hstep hτ n
    induction n with
    | zero => simp [hzero]
    | succ k ih =>
      simp_rw [hstep k]
      calc
        _ ≤ Real.sqrt (∑ i : Fin N, (S (e k) i) ^ 2) +
          Real.sqrt (∑ i : Fin N, (τ k i) ^ 2) := minkowski N (S (e k)) (τ k)
        _ ≤ (k : ℝ) * δ + δ := add_le_add ((hS (e k)).trans ih) (hτ k)
        _ = ((k + 1 : ℕ) : ℝ) * δ := by rw [Nat.cast_succ, add_mul, one_mul]

end CflLaxStabilityDag.ReductionGate
