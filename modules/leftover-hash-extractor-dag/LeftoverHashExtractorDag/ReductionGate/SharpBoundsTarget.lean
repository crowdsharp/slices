import LeftoverHashExtractorDag.Specs

namespace LeftoverHashExtractorDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  classical
  intro collision cs S U M H P hS hM hP hmass hUniversal
  let δ (s : Fin S) (y : Fin M) :=
    (∑ x ∈ Finset.univ.filter (fun x : Fin U => H s x = y), P x) - (1 : ℝ) / (M : ℝ)
  exact (cs S M δ hS hM).trans
    (mul_le_mul_of_nonneg_left (collision S U M H P hS hM hP hmass hUniversal)
      (mul_nonneg (div_nonneg zero_le_one (by norm_num)) (Nat.cast_nonneg M)))

#print axioms reduction_gate_ok
end LeftoverHashExtractorDag.ReductionGate
