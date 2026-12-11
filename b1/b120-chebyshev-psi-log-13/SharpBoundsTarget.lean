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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b120-chebyshev-psi-log-13/ (exclude .lake/) -/


namespace SharpBounds

/-- Chebyshev Second Function ψ(13) = log(lcm(1..13)) ≥ C (≈ 12.7949) (Exact Chebyshev ψ(13) ≈ 12.79486). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log (((Finset.Icc 1 13).lcm id : ℕ) : ℝ)

theorem target_bound : target_pred (1593 / 125) := by
  have h : (Finset.Icc (1 : ℕ) 13).lcm id = 360360 := by rfl
  have hc : (((Finset.Icc (1 : ℕ) 13).lcm id : ℕ) : ℝ) = 360360 := by norm_num [h]
  unfold target_pred
  rw [hc]
  have hlog360360 : Real.log 360360 = (18:ℝ)*Real.log 2 + Real.log (45045/32768:ℝ) := by
    calc Real.log 360360 = Real.log ((2:ℝ)^18 * (45045/32768:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo360360 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (12277/77813:ℝ) by norm_num) (by norm_num : (12277/77813:ℝ) < 1) 12
  rw [show (1+(12277/77813:ℝ))/(1-(12277/77813:ℝ)) = (45045/32768:ℝ) by norm_num] at hlo360360
  norm_num [Finset.sum_range_succ] at hlo360360
  have hhi360360 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (12277/77813:ℝ) by norm_num) (by norm_num : (12277/77813:ℝ) < 1) 12
  rw [show (1+(12277/77813:ℝ))/(1-(12277/77813:ℝ)) = (45045/32768:ℝ) by norm_num] at hhi360360
  norm_num [Finset.sum_range_succ] at hhi360360
  rw [hlog360360]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo360360, hhi360360]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
