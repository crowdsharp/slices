/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w8_gv_finite_ge_one/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Lemmas

/-- Finite Gilbert–Varshamov Non-Triviality M_GV ≥ 1. -/
noncomputable def lemma_w8_gv_finite_ge_one_spec : Prop :=
  ∀ n t : ℕ, t ≤ n → 1 ≤ 2 ^ n / (∑ j ∈ Finset.range (t + 1), Nat.choose n j)

theorem target_lemma : lemma_w8_gv_finite_ge_one_spec := by
  intro n t ht
  let v := ∑ j ∈ Finset.range (t + 1), Nat.choose n j
  have hv1 : 1 ≤ v := by
    have hc := Finset.single_le_sum (f := fun j : ℕ => Nat.choose n j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ t))
    simpa only [v, Nat.choose_zero_right] using hc
  have hvt : v ≤ 2 ^ n := by
    rw [← Nat.sum_range_choose n]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ ht)) (fun _ _ _ => Nat.zero_le _)
  exact Nat.succ_le_of_lt (Nat.div_pos hvt hv1)

#print axioms target_lemma

end CrowdSharp.Lemmas
