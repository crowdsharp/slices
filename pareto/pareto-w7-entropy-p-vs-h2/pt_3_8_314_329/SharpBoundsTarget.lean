/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w7_entropy_p_vs_h2/ -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Probability p vs. Binary Entropy H₂(p) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ ∃ k ∈ ({4, 8, 12} : Finset ℕ), ((k : ℝ) / 32) ≤ x ∧ y ≤ -(((k : ℝ) / 32) * (Real.log ((k : ℝ) / 32) / Real.log 2) + (1 - (k : ℝ) / 32) * (Real.log (1 - (k : ℝ) / 32) / Real.log 2))

private theorem entropy_from_powers {k l p q : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hs : k + l = 32)
    (hq : 0 < q) (hp : p ≤ 5 * q)
    (hpow : (k ^ k * l ^ l) ^ q ≤ 2 ^ (32 * (5 * q - p))) :
    (p : ℝ) / q ≤ -(((k : ℝ) / 32) * (Real.log ((k : ℝ) / 32) / Real.log 2) +
      (1 - (k : ℝ) / 32) * (Real.log (1 - (k : ℝ) / 32) / Real.log 2)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hs' : (k : ℝ) + (l : ℝ) = 32 := by exact_mod_cast hs
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hPowReal : (((k : ℝ) ^ k) * ((l : ℝ) ^ l)) ^ q ≤
      (2 : ℝ) ^ (32 * (5 * q - p)) := by exact_mod_cast hpow
  have H := Real.log_le_log (pow_pos (mul_pos (pow_pos hk' _) (pow_pos hl' _)) _) hPowReal
  rw [Real.log_pow, Real.log_pow,
    Real.log_mul (pow_ne_zero _ hk'.ne') (pow_ne_zero _ hl'.ne'),
    Real.log_pow, Real.log_pow] at H
  have hBound : (q : ℝ) * ((k : ℝ) * Real.log k + (l : ℝ) * Real.log l) ≤
      32 * (5 * (q : ℝ) - (p : ℝ)) * Real.log 2 := by
    simpa only [Nat.cast_mul, Nat.cast_sub hp, Nat.cast_ofNat] using H
  have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hdiff : (1 : ℝ) - (k : ℝ) / 32 = (l : ℝ) / 32 := by linarith only [hs']
  have hmul (u v : ℝ) : (u * (v / Real.log 2)) * Real.log 2 = u * v := by
    rw [mul_assoc, div_mul_cancel₀ _ hlog.ne']
  rw [hdiff, Real.log_div hk'.ne' (by norm_num),
    Real.log_div hl'.ne' (by norm_num), h32]
  apply (div_le_iff₀ hq').2
  apply le_of_mul_le_mul_right _ hlog
  rw [mul_right_comm (-(_ + _)) (q : ℝ), neg_mul, add_mul, hmul, hmul]
  have hsLog := congrArg (fun x : ℝ => x * (q : ℝ) * Real.log 2) hs'
  nlinarith only [hBound, hsLog]

set_option maxRecDepth 4096 in
theorem target_point : pareto_pred (3 / 8) (314 / 329) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 12, by simp, by norm_num, ?_⟩
  exact entropy_from_powers (k := 12) (l := 20) (p := 314) (q := 329)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms target_point

end CrowdSharp.Pareto
