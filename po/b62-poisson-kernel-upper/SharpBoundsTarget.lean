import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/po/b62-poisson-kernel-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Poisson kernel Harnack upper bound: `(1 - r^2) / (1 - 2*r*cos θ + r^2) ≤ C * (1 + r) / (1 - r)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ r θ : ℝ, 0 ≤ r → r < 1 →
    (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) ≤ C * ((1 + r) / (1 - r))

theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro r θ hr hr₁
  rw [one_mul]
  have hlo : 0 < 1-r := sub_pos.mpr hr₁
  have hhi : 0 < 1+r := by linarith
  have hD : (1-r)^2 ≤ 1-2*r*Real.cos θ+r^2 := by
    nlinarith only [mul_nonneg hr (sub_nonneg.mpr (Real.cos_le_one θ))]
  have hn : 0 ≤ 1-r^2 := by nlinarith only [mul_nonneg hlo.le hhi.le]
  calc
    _ ≤ (1-r^2)/(1-r)^2 := div_le_div_of_nonneg_left hn (sq_pos_of_pos hlo) hD
    _ = _ := by field_simp [hlo.ne']; ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
