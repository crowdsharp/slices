/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_binom_pow6_pos/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- Sum > 0 -/
noncomputable def lemma_w16_binom_pow6_pos_spec : Prop :=
  ∀ n : ℕ, 0 < ∑ k ∈ Finset.range (n + 1), (((Nat.choose n k) : ℝ) ^ 6)

private theorem sum_choose_powers_ge_one (n : ℕ) :
    (1 : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) ^ 6 := by
  have h := Finset.single_le_sum (s := Finset.range (n + 1))
    (f := fun k : ℕ => (Nat.choose n k : ℝ) ^ 6) (a := 0)
    (fun k _ => by positivity) (by simp)
  simpa using h

theorem target_lemma : lemma_w16_binom_pow6_pos_spec := by
  intro n
  exact lt_of_lt_of_le (by norm_num) (sum_choose_powers_ge_one n)

#print axioms target_lemma

end CrowdSharp.Lemmas
