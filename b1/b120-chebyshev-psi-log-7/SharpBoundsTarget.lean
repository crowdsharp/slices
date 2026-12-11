module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b120-chebyshev-psi-log-7/ (exclude .lake/) -/


namespace SharpBounds

/-- Chebyshev Second Function ψ(7) = log(lcm(1..7)) ≥ C (≈ 6.0403) (Exact Chebyshev ψ(7) ≈ 6.04025). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log (((Finset.Icc 1 7).lcm id : ℕ) : ℝ)

theorem target_bound : target_pred (151 / 25) := by
  have h : (Finset.Icc (1 : ℕ) 7).lcm id = 420 := by rfl
  have hc : (((Finset.Icc (1 : ℕ) 7).lcm id : ℕ) : ℝ) = 420 := by norm_num [h]
  unfold target_pred
  rw [hc]
  have hlog420 : Real.log 420 = (8:ℝ)*Real.log 2 + Real.log (105/64:ℝ) := by
    calc Real.log 420 = Real.log ((2:ℝ)^8 * (105/64:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo420 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (41/169:ℝ) by norm_num) (by norm_num : (41/169:ℝ) < 1) 12
  rw [show (1+(41/169:ℝ))/(1-(41/169:ℝ)) = (105/64:ℝ) by norm_num] at hlo420
  norm_num [Finset.sum_range_succ] at hlo420
  have hhi420 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (41/169:ℝ) by norm_num) (by norm_num : (41/169:ℝ) < 1) 12
  rw [show (1+(41/169:ℝ))/(1-(41/169:ℝ)) = (105/64:ℝ) by norm_num] at hhi420
  norm_num [Finset.sum_range_succ] at hhi420
  rw [hlog420]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo420, hhi420]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
