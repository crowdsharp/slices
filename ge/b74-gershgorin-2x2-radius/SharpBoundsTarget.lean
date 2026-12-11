import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ge/b74-gershgorin-2x2-radius/ (exclude .lake/) -/


namespace SharpBounds

/-- Gershgorin localization for 2×2 symmetric eigenvalues: `|(a+d + √((a-d)^2 + 4b^2))/2 - a| ≤ C*(|b| + |a-d|)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b d : ℝ,
    |(a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2 - a| ≤ C * (|b| + |a - d|)

theorem target_bound : target_pred (1) := by
  intro a b d
  rw [one_mul]
  let s := Real.sqrt ((a-d)^2+4*b^2)
  have hn : 0 ≤ s := Real.sqrt_nonneg _
  have hB : s ≤ |a-d|+2*|b| := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    nlinarith only [sq_abs (a-d), sq_abs b, mul_nonneg (abs_nonneg (a-d)) (abs_nonneg b)]
  change |(a+d+s)/2-a| ≤ |b| + |a-d|
  rw [abs_le]
  constructor <;> linarith only [hB,hn,le_abs_self (a-d),neg_le_abs (a-d),abs_nonneg b]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
