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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b120-chebyshev-psi-log-12/ (exclude .lake/) -/


namespace SharpBounds

/-- Chebyshev Second Function ψ(12) = log(lcm(1..12)) ≥ C (≈ 10.2299) (Exact Chebyshev ψ(12) ≈ 10.22991). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log (((Finset.Icc 1 12).lcm id : ℕ) : ℝ)

theorem target_bound : target_pred (10179 / 1000) := by
  have h : (Finset.Icc (1 : ℕ) 12).lcm id = 27720 := by rfl
  have hc : (((Finset.Icc (1 : ℕ) 12).lcm id : ℕ) : ℝ) = 27720 := by norm_num [h]
  unfold target_pred
  rw [hc]
  have hlog27720 : Real.log 27720 = (14:ℝ)*Real.log 2 + Real.log (3465/2048:ℝ) := by
    calc Real.log 27720 = Real.log ((2:ℝ)^14 * (3465/2048:ℝ)) := by norm_num
         _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow]; norm_num
  have hlo27720 := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1417/5513:ℝ) by norm_num) (by norm_num : (1417/5513:ℝ) < 1) 12
  rw [show (1+(1417/5513:ℝ))/(1-(1417/5513:ℝ)) = (3465/2048:ℝ) by norm_num] at hlo27720
  norm_num [Finset.sum_range_succ] at hlo27720
  have hhi27720 := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1417/5513:ℝ) by norm_num) (by norm_num : (1417/5513:ℝ) < 1) 12
  rw [show (1+(1417/5513:ℝ))/(1-(1417/5513:ℝ)) = (3465/2048:ℝ) by norm_num] at hhi27720
  norm_num [Finset.sum_range_succ] at hhi27720
  rw [hlog27720]
  try simp only [Real.log_one,add_zero]
  linarith only [Real.log_two_lt_d9, Real.log_two_gt_d9, hlo27720, hhi27720]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
