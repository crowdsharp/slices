import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w12-bhatia-davis-variance-envelope-mu-2`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w12-bhatia-davis-variance-envelope-mu-2/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w12-bhatia-davis-variance-envelope-mu-2`, `S-2192`):
    Bhatia–Davis All-n Mean-Constrained Variance Upper Bound on [0, 5] at Mean μ = 2.
    Proves Bhatia & Davis's (2000) sharp variance upper bound Var(X) ≤ (M − μ)(μ − m) = 6 across all finite probability distributions on [0, 5] with mean 2.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w12-bhatia-davis-variance-envelope-mu-2/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ (5 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = (2 : ℝ) →
    (∑ i : Fin n, w i * (x i - (2 : ℝ)) ^ 2) ≤ (6 : ℝ)

theorem target_theorem : target_conjecture := by
  intro n w x hw hmass hmean
  have hpoint (i : Fin n) : w i * (x i - 2) ^ 2 ≤
      w i * ((1 : ℝ) * x i + 4) := by
    obtain ⟨hwi, hxi, hcap⟩ := hw i
    apply mul_le_mul_of_nonneg_left _ hwi
    nlinarith only [mul_nonneg hxi (sub_nonneg.mpr hcap)]
  refine (Finset.sum_le_sum (fun i _ => hpoint i)).trans ?_
  have hlinear (i : Fin n) : w i * ((1 : ℝ) * x i + 4) =
      (1 : ℝ) * (w i * x i) + (4 : ℝ) * w i := by ring
  simp only [hlinear, Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hmean]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
