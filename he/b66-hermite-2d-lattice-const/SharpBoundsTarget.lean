import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under he/b66-hermite-2d-lattice-const/ (exclude .lake/) -/


namespace SharpBounds

/-- 2D Hermite constant via Gauss reduction: `|μ| ≤ 1/2 ∧ 1 ≤ μ^2 + h^2 ∧ h > 0 → 1 / h ≤ C` (`C = 2/√3`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ mu h : ℝ, -((1 : ℝ)/2) ≤ mu → mu ≤ (1 : ℝ)/2 → 1 ≤ mu ^ 2 + h ^ 2 → 0 < h →
    1 / h ≤ C

theorem target_bound : target_pred (1.15470054) := by
  have hC : (0 : ℝ) < 1.15470054 := by norm_num
  refine ⟨hC, ?_⟩
  intro mu h hlo hhi hsum hh
  have hlo' : 0 ≤ mu + 1 / 2 := by linarith
  have hhi' : 0 ≤ 1 / 2 - mu := by linarith
  have hmu : mu ^ 2 ≤ (1 : ℝ) / 4 := by
    nlinarith [mul_nonneg hlo' hhi']
  have hsq : 3 / 4 ≤ h ^ 2 := by linarith
  apply (div_le_iff₀ hh).2
  by_contra! hn
  have hh' : h < (1 : ℝ) / 1.15470054 := (lt_div_iff₀ hC).2 (by simpa only [mul_comm] using hn)
  have hdiv : (0 : ℝ) ≤ 1 / 1.15470054 := by norm_num
  have hu : h ^ 2 ≤ ((1 : ℝ) / 1.15470054) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 / 1.15470054 - h by linarith) (add_nonneg hdiv hh.le)]
  have hn' : ((1 : ℝ) / 1.15470054) ^ 2 < 3 / 4 := by norm_num
  exact (not_lt_of_ge hsq) (hu.trans_lt hn')

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
