import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Real.Sqrt

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/b68-carleman-2term/ (exclude .lake/) -/


namespace SharpBounds

/-- 2-term Carleman inequality: `a1 + √(a1 * a2) ≤ C * (a1 + a2)` for `a1, a2 ≥ 0` (`C = 3/2`, sharp `(1+√2)/2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a1 a2 : ℝ, 0 ≤ a1 → 0 ≤ a2 → a1 + Real.sqrt (a1 * a2) ≤ C * (a1 + a2)

theorem target_bound : target_pred (1.207106781187) := by
  let k : ℝ := 1.207106781187
  refine ⟨by norm_num,?_⟩
  intro a b ha hb
  have hk : 0 ≤ k := by norm_num [k]
  have hk' : 0 ≤ k-1 := by norm_num [k]
  have hcoeff : 0 ≤ 4*k*(k-1)-1 := by norm_num [k]
  have hsq : a*b ≤ ((k-1)*a+k*b)^2 := by
    nlinarith only [sq_nonneg ((k-1)*a-k*b),mul_nonneg hcoeff (mul_nonneg ha hb)]
  have h := (Real.sqrt_le_iff).mpr
    ⟨add_nonneg (mul_nonneg hk' ha) (mul_nonneg hk hb),hsq⟩
  change a+Real.sqrt (a*b) ≤ k*(a+b)
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
