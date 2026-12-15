import MaysTheoremDag.Specs
namespace MaysTheoremDag.ReductionGate
open MaysTheoremDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro _ tie majority n f _ anonymous neutral respond v hv
  have forcePositive (w : Fin n → ℤ) (hw : IsTernaryProfile w) (hs : 0 < ∑ i : Fin n, w i) :
      f w = 1 := by
    obtain ⟨u, hu, hsum, hle, hlt⟩ := majority n w hw hs
    have ht := tie n f anonymous neutral u hu hsum
    exact respond u w hu hw hle hlt (by omega)
  unfold voteSgn
  by_cases hp : 0 < ∑ i : Fin n, v i
  · rw [if_pos hp]
    exact forcePositive v hv hp
  · rw [if_neg hp]
    by_cases hn : (∑ i : Fin n, v i) < 0
    · rw [if_pos hn]
      have hneg : IsTernaryProfile (fun i => -v i) := by
        intro i
        have hi := hv i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with hi | hi | hi <;> simp [hi]
      have hs : 0 < ∑ i : Fin n, -v i := by rw [Finset.sum_neg_distrib]; omega
      have h := forcePositive (fun i => -v i) hneg hs
      rw [neutral v hv] at h
      omega
    · rw [if_neg hn]
      exact tie n f anonymous neutral v hv (by omega)
#print axioms reduction_gate_ok
end MaysTheoremDag.ReductionGate
