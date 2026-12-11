/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_faulhaber_k9_pos/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Faulhaber 9th-Power Sums Positivity -/
noncomputable def lemma_w13_faulhaber_k9_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 9

private theorem last_power_le_sum (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ 9 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 9 := by
  apply Finset.single_le_sum (s := Finset.Icc 1 n) (f := fun k : ℕ => (k : ℝ) ^ 9) (a := n)
  · intro k _
    positivity
  · exact Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
theorem target_lemma : lemma_w13_faulhaber_k9_pos_spec := by
  intro n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact lt_of_lt_of_le (pow_pos hp _) (last_power_le_sum n hn)

#print axioms target_lemma

end CrowdSharp.Lemmas
