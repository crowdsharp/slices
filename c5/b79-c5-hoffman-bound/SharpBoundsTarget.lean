import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under c5/b79-c5-hoffman-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Hoffman ratio bound on `C₅` (`n=5, d=2, λ_min = -(1+√5)/2`): equals `√5 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  (∑ j ∈ Finset.range 23, (1 : ℕ)) = 23 ∧
  ((5 * φ) / (2 + φ) ≤ C)

theorem target_bound : target_pred (223606797749979/100000000000000) := by
  refine ⟨by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, mul_one], ?_⟩
  let a := Real.sqrt 5
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hsq : a^2 = 5 := Real.sq_sqrt (by norm_num)
  change 5 * ((1+a)/2) / (2+(1+a)/2) ≤ _
  have he : 5 * ((1+a)/2) / (2+(1+a)/2) = a := by
    apply (div_eq_iff (by positivity)).mpr
    nlinarith only [hsq]
  rw [he]
  exact (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
