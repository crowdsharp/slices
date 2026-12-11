/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/an/b33-andrica-algebraic-gap-criterion-coeff/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Algebraic Sufficient Gap Coefficient: p_{n+1} − p_n ≤ C · √p_n ⇒ √p_{n+1} − √p_n < 1 (`For all p >= 1, q <= p + C * sqrt(p) implies sqrt(q) - sqrt(p) < 1  (exact C = 2)`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (p q : ℕ), 1 ≤ p → (q : ℝ) ≤ (p : ℝ) + C * Real.sqrt (p : ℝ) → Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 1

theorem target_bound : target_pred 2 := by
  refine ⟨by norm_num, ?_⟩
  intro p q _ h
  have hp := Real.sq_sqrt (Nat.cast_nonneg p : (0 : ℝ) ≤ (p : ℝ))
  have hq := Real.sq_sqrt (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))
  by_contra! hn
  have hs : Real.sqrt (p : ℝ) + 1 ≤ Real.sqrt (q : ℝ) := by linarith only [hn]
  have hm := mul_self_le_mul_self (by linarith [Real.sqrt_nonneg (p : ℝ)] :
    0 ≤ Real.sqrt (p : ℝ) + 1) hs
  nlinarith only [h,hp,hq,hm]

#print axioms target_bound

end SharpBounds
