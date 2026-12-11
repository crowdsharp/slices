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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b120-chebyshev-psi-log-19/ (exclude .lake/) -/


namespace SharpBounds

/-- Chebyshev Second Function ψ(19) = log(lcm(1..19)) ≥ C (≈ 19.2657) (Exact Chebyshev ψ(19) ≈ 19.26566). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log (((Finset.Icc 1 19).lcm id : ℕ) : ℝ)

theorem target_bound : target_pred (3853 / 200) := by
  have h : (Finset.Icc (1 : ℕ) 19).lcm id = 232792560 := by rfl
  have hc : (((Finset.Icc (1 : ℕ) 19).lcm id : ℕ) : ℝ) = 232792560 := by norm_num [h]
  unfold target_pred
  rw [hc]
  have hlog232792560 : Real.log 232792560 = (27:ℝ)*Real.log 2 + Real.log (14549535/8388608:ℝ) := by
    calc Real.log 232792560 = Real.log ((2:ℝ)^27 * (14549535/8388608:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo232792560 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (6160927/22938143:ℝ) by norm_num) (by norm_num : (6160927/22938143:ℝ) < 1) 12
  rw [show (1+(6160927/22938143:ℝ))/(1-(6160927/22938143:ℝ)) = (14549535/8388608:ℝ) by norm_num] at hlo232792560
  norm_num [Finset.sum_range_succ] at hlo232792560
  have hhi232792560 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (6160927/22938143:ℝ) by norm_num) (by norm_num : (6160927/22938143:ℝ) < 1) 12
  rw [show (1+(6160927/22938143:ℝ))/(1-(6160927/22938143:ℝ)) = (14549535/8388608:ℝ) by norm_num] at hhi232792560
  norm_num [Finset.sum_range_succ] at hhi232792560
  rw [hlog232792560]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo232792560, hhi232792560]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
