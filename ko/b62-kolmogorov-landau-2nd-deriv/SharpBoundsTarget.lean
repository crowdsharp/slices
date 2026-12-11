import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Optimal Taylor balancing powering Hadamard–Landau's inequality: `∀ M0 M2 > 0, (M0 / h + M2 * h / 2)^2 ≤ C * M0 * M2` at `h = √(2*M0/M2)` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ M0 M2 : ℝ, 0 < M0 → 0 < M2 →
    let h := Real.sqrt (2 * M0 / M2)
    (M0 / h + M2 * h / 2) ^ 2 ≤ C * M0 * M2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro M0 M2 h0 h2
  let h := Real.sqrt (2*M0/M2)
  change (M0/h+M2*h/2)^2 ≤ _
  have hh : 0<h := Real.sqrt_pos.mpr (div_pos (by positivity) h2)
  have hs : h^2=2*M0/M2 := Real.sq_sqrt (by positivity)
  have hm : M2*h^2=2*M0 := by rw [hs,mul_comm,div_mul_cancel₀ _ h2.ne']
  have he : M0/h=M2*h/2 := by
    apply (div_eq_iff hh.ne').mpr
    nlinarith only [hm]
  rw [he,show M2*h/2+M2*h/2=M2*h by ring,mul_pow]
  calc
    _ = M2*(M2*h^2) := by ring
    _ ≤ _ := by rw [hm]; nlinarith
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
