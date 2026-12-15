import DobrushinMarkovMixingDag.Specs
import Mathlib.Tactic.Ring

open scoped Classical

namespace DobrushinMarkovMixingDag.ReductionGate


theorem reduction_gate_ok : DobrushinMarkovMixingDag.Specs.ReductionGateSpec := by
  intro cancel residual contract n P π₀ μ ν ε _ _ _ hP hrows _ hπ _ hμ hν
  obtain ⟨hq, hsum⟩ := residual n P π₀ ε (fun i j => (hP i j).2) hrows hπ
  simp_rw [cancel n P π₀ μ ν ε hμ hν]
  refine (mul_le_mul_of_nonneg_left
    (contract n (fun i j => P i j - ε * π₀ j) (fun i => μ i - ν i) (1 - ε) hq hsum)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  ring

end DobrushinMarkovMixingDag.ReductionGate
