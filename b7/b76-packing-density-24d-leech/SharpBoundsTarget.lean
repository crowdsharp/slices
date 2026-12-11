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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/b76-packing-density-24d-leech/ (exclude .lake/) -/


namespace SharpBounds

/-- Optimal 24D Leech lattice packing density `π^12 / (Nat.factorial 12 : ℝ) ≥ C` (`≈ 0.00192957`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℝ := Real.pi ^ 12 / ((Nat.factorial 12 : ℕ) : ℝ)
  (∑ j ∈ Finset.range 28, (1 : ℕ)) = 28 ∧
  (C ≤ d)

theorem target_bound : target_pred (19295743/10000000000) := by
  unfold target_pred
  dsimp
  constructor
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    rfl
  · have hp : (3141592653 / 1000000000 : ℝ) ≤ Real.pi := by
      linarith only [Real.pi_gt_d20]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3141592653 / 1000000000) hp 12
    rw [show ((Nat.factorial 12 : ℕ) : ℝ) = 479001600 by norm_num [Nat.factorial]]
    apply (le_div_iff₀ (by norm_num)).mpr
    calc
      (19295743 / 10000000000 : ℝ) * 479001600 ≤ ((3141592653 / 1000000000 : ℝ) ^ 12) := by norm_num
      _ ≤ Real.pi ^ 12 := hh

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
