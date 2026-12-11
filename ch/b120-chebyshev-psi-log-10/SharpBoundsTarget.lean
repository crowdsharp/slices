module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b120-chebyshev-psi-log-10/ (exclude .lake/) -/


namespace SharpBounds

/-- Chebyshev Second Function ψ(10) = log(lcm(1..10)) ≥ C (≈ 7.8320) (Exact Chebyshev ψ(10) ≈ 7.83201). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log (((Finset.Icc 1 10).lcm id : ℕ) : ℝ)

theorem target_bound : target_pred (3891 / 500) := by
  have h : (Finset.Icc (1 : ℕ) 10).lcm id = 2520 := by rfl
  have hc : (((Finset.Icc (1 : ℕ) 10).lcm id : ℕ) : ℝ) = 2520 := by norm_num [h]
  unfold target_pred
  rw [hc]
  have hlog2520 : Real.log 2520 = (11:ℝ)*Real.log 2 + Real.log (315/256:ℝ) := by
    calc Real.log 2520 = Real.log ((2:ℝ)^11 * (315/256:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo2520 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (59/571:ℝ) by norm_num) (by norm_num : (59/571:ℝ) < 1) 12
  rw [show (1+(59/571:ℝ))/(1-(59/571:ℝ)) = (315/256:ℝ) by norm_num] at hlo2520
  norm_num [Finset.sum_range_succ] at hlo2520
  have hhi2520 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (59/571:ℝ) by norm_num) (by norm_num : (59/571:ℝ) < 1) 12
  rw [show (1+(59/571:ℝ))/(1-(59/571:ℝ)) = (315/256:ℝ) by norm_num] at hhi2520
  norm_num [Finset.sum_range_succ] at hhi2520
  rw [hlog2520]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo2520, hhi2520]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
