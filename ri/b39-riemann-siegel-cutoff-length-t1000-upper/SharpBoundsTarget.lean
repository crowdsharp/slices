import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ri/b39-riemann-siegel-cutoff-length-t1000-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Riemann–Siegel Main-Sum Cutoff Scale √(1000 / (2π)) ≤ C at Height T = 1000 (`sqrt(1000 / (2 * pi)) <= C  (12.615663... -> floor = 12 Dirichlet terms)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x ∧ x ^ 2 = 1000 / (2 * Real.pi) → x ≤ C

theorem target_bound : target_pred (12615662611/1000000000) := by
  intro x ⟨hx,he⟩
  have hdiv : (1000 : ℝ)/(2*Real.pi) ≤ (12.615662611 : ℝ)^2 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [Real.pi_gt_d20]
  rw [← he] at hdiv
  nlinarith only [hdiv, hx]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
