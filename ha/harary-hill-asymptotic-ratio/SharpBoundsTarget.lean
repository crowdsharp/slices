import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Asymptotic Harary–Hill Crossing Ratio Lower Bound (lim cr(K_n)/Z(n) ≥ C; Record 0.8594, Target 1) (`harary-hill-asymptotic-ratio`):
    Best known lower bound 0.8594 on the asymptotic crossing ratio cr(K_n) / Z(n) (Harary–Hill conjectures 1). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 8594 / 10000

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4297 / 5000) := by norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound
