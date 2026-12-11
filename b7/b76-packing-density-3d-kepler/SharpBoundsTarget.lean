import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/b76-packing-density-3d-kepler/ (exclude .lake/) -/


namespace SharpBounds

/-- Optimal 3D Kepler–Hales sphere packing density `π / (3 * √2) ≥ C` (`≈ 0.74048049`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℝ := Real.pi / (3 * Real.sqrt 2)
  (∑ j ∈ Finset.range 25, (1 : ℕ)) = 25 ∧
  (C ≤ d)

theorem target_bound : target_pred (7404804892/10000000000) := by
  unfold target_pred
  dsimp
  constructor
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    rfl
  · have hp : (3141592653 / 1000000000 : ℝ) ≤ Real.pi := by
      linarith only [Real.pi_gt_d20]
    have hs : Real.sqrt 2 ≤ (1414213563 / 1000000000 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      (7404804892 / 10000000000 : ℝ) * (3 * Real.sqrt 2) ≤ 3141592653 / 1000000000 := by
        linarith only [hs]
      _ ≤ Real.pi := hp

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
