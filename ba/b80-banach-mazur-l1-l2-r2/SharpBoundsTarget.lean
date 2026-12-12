import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ba/b80-banach-mazur-l1-l2-r2/ (exclude .lake/) -/


namespace SharpBounds

/-- Banach–Mazur distance `d_BM(ℓ₁², ℓ₂²) = Real.sqrt 2 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℝ := 2
  (∑ j ∈ Finset.range 25, (1 : ℕ)) = 25 ∧
  (Real.sqrt n ≤ C)

theorem target_bound : target_pred (1.414213562374) := by
  unfold target_pred
  dsimp only
  constructor
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  · exact (Real.sqrt_le_left (by norm_num)).2 (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
