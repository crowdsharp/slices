/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_coupon_m3_pos/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- n² H_n^(3) > 0 -/
noncomputable def lemma_w16_coupon_m3_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < ((n : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 3)

private theorem first_term_le_sum (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 3) := by
  have h := Finset.single_le_sum (s := Finset.Icc 1 n)
    (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 3)) (a := 1)
    (fun k _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
  simpa using h
theorem target_lemma : lemma_w16_coupon_m3_pos_spec := by
  intro n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact mul_pos (pow_pos hpos 2) (lt_of_lt_of_le (by norm_num) (first_term_le_sum n hn))

#print axioms target_lemma

end CrowdSharp.Lemmas
