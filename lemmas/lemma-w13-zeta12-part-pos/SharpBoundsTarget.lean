/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_zeta12_part_pos/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- ζ_12(n) > 0 -/
noncomputable def lemma_w13_zeta12_part_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 12)

private theorem first_term_le_sum (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 12) := by
  have h := Finset.single_le_sum (s := Finset.Icc 1 n)
    (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 12)) (a := 1)
    (fun k _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
  simpa using h
theorem target_lemma : lemma_w13_zeta12_part_pos_spec := by
  intro n hn
  exact lt_of_lt_of_le (by norm_num) (first_term_le_sum n hn)

#print axioms target_lemma

end CrowdSharp.Lemmas
