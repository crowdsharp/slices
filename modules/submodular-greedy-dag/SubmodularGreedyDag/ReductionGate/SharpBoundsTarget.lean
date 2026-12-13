import SubmodularGreedyDag.Specs

open scoped Classical

namespace SubmodularGreedyDag.ReductionGate


theorem reduction_gate_ok : SubmodularGreedyDag.Specs.ReductionGateSpec := by
  intro step contract expBound n k f S hk hzero hmono hsub hS hgreedy T hT
  have hfT : 0 ≤ f T := by
    rw [← hzero]
    exact hmono ∅ T (Finset.empty_subset _)
  have h := contract k (f T) (fun t => f (S t)) hk hfT (by rw [hS, hzero])
    (fun t ht => step n k f (S t) (S (t + 1)) T hk hT hmono hsub (hgreedy t ht).choose_spec.2)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (expBound k hk) 1) hfT).trans h

end SubmodularGreedyDag.ReductionGate
