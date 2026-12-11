/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w11_redundancy_nonneg/ -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Sphere-Packing Redundancy Floor Non-Negativity. -/
noncomputable def lemma_w11_redundancy_nonneg_spec : Prop :=
  ∀ n t : ℕ, 0 ≤ Real.log ((∑ j ∈ Finset.range (t + 1), Nat.choose n j : ℕ) : ℝ) / Real.log 2

theorem target_lemma : lemma_w11_redundancy_nonneg_spec := by
  intro n t
  have hs := Finset.single_le_sum (f := fun j : ℕ => Nat.choose n j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ t))
  have hv : 1 ≤ ∑ j ∈ Finset.range (t + 1), Nat.choose n j := by
    simpa only [Nat.choose_zero_right] using hs
  have hv' : (1 : ℝ) ≤ ((∑ j ∈ Finset.range (t + 1), Nat.choose n j : ℕ) : ℝ) :=
    by exact_mod_cast hv
  exact div_nonneg (Real.log_nonneg hv') (Real.log_pos (by norm_num)).le

#print axioms target_lemma

end CrowdSharp.Lemmas
