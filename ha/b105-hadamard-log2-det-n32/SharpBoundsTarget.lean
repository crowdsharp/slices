module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b105-hadamard-log2-det-n32/ (exclude .lake/) -/


namespace SharpBounds

/-- Hadamard Maximal Determinant Log-Bound log₂(32^{16}) ≤ C (≈ 80.00) (Hadamard determinant inequality for ±1 matrices of order n = 32). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((32 : ℝ) / 2) * (Real.log (32 : ℝ) / Real.log (2 : ℝ)) ≤ C

theorem target_bound : target_pred (80) := by
  unfold target_pred
  have hlog32 : Real.log 32 = (5:ℝ)*Real.log 2 + Real.log (1:ℝ) := by
    calc Real.log 32 = Real.log ((2:ℝ)^5 * (1:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  rw [hlog32]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
