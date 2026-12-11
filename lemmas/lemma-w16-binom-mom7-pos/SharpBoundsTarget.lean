/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_binom_mom7_pos/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Lemmas

/-- M_7(n) > 0 -/
noncomputable def lemma_w16_binom_mom7_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < ∑ k ∈ Finset.range (n + 1), ((k : ℝ) ^ 7) * ((Nat.choose n k) : ℝ)

private theorem last_term_le (n : ℕ) :
    (n : ℝ) ^ 7 ≤ ∑ k ∈ Finset.range (n + 1), ((k : ℝ) ^ 7) * ((Nat.choose n k) : ℝ) := by
  have h := Finset.single_le_sum (s := Finset.range (n + 1))
    (f := fun k : ℕ => (k : ℝ) ^ 7 * (Nat.choose n k : ℝ)) (a := n)
    (fun k _ => by positivity) (by simp)
  simpa using h
theorem target_lemma : lemma_w16_binom_mom7_pos_spec := by
  intro n hn
  have h : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact lt_of_lt_of_le (pow_pos h _) (last_term_le n)

#print axioms target_lemma

end CrowdSharp.Lemmas
