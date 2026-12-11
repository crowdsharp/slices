import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sn/b67-snell-law-critical-angle/ (exclude .lake/) -/


namespace SharpBounds

/-- Snell's law transmission guarantee when `0 < n1 ≤ n2`: `|(n1 / n2) * sin θ| ≤ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n1 n2 θ : ℝ, 0 < n1 → n1 ≤ n2 → |(n1 / n2) * Real.sin θ| ≤ C

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num,?_⟩
  intro n1 n2 θ h1 h12
  have h2 := h1.trans_le h12
  have hratio : 0 ≤ n1/n2 := div_nonneg h1.le h2.le
  rw [abs_mul,abs_of_nonneg hratio]
  calc
    _ ≤ (n1/n2)*1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hratio
    _ ≤ 1 := by simpa only [mul_one] using (div_le_one h2).2 h12

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
