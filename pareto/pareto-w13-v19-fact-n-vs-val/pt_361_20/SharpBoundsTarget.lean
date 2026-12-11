/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w13_v19_fact_n_vs_val/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. v_19(n!) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (19 : ℝ) ≤ x ∧ (1 : ℝ) ≤ y ∧ ∃ n ∈ ({19, 38, 361} : Finset ℕ), x ≤ (n : ℝ) ∧ (((padicValNat 19 (Nat.factorial n)) : ℝ)) ≤ y

private instance prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem valuation_formula {n : ℕ} (h0 : n ≠ 0) (hn : n < 19 ^ 3) :
    padicValNat 19 n.factorial = n / 19 + n / 361 := by
  have hlog : Nat.log 19 n < 3 :=
    (Nat.log_lt_iff_lt_pow (by decide) h0).2 hn
  have h := multiplicity_factorial (p := 19) hlog
  have hs : Finset.Ico (1 : ℕ) 3 = {1, 2} := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hs, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
  norm_num at h
  simpa only [padicValNat, Nat.fst_maxPowDvdDiv] using h
theorem target_point : pareto_pred 361 (20) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 361, by simp, by norm_num, ?_⟩
  rw [valuation_formula (by decide) (by decide)]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
