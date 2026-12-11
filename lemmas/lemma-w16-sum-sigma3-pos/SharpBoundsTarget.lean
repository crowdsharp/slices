/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_sum_sigma3_pos/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- Σ σ_3(k) > 0 -/
noncomputable def lemma_w16_sum_sigma3_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Nat.divisors k, ((d : ℝ) ^ 3)

private theorem sum_ge_self_pow (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ 3 ≤ ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Nat.divisors k, (d : ℝ) ^ 3 := by
  have hmem : n ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
  have hsingle : (n : ℝ) ^ 3 ≤ ∑ d ∈ Nat.divisors n, (d : ℝ) ^ 3 :=
    Finset.single_le_sum (s := Nat.divisors n) (f := fun d : ℕ => (d : ℝ) ^ 3)
      (fun d _ => by positivity) hmem
  exact hsingle.trans
    (Finset.single_le_sum (s := Finset.Icc 1 n)
      (f := fun k : ℕ => ∑ d ∈ Nat.divisors k, (d : ℝ) ^ 3) (a := n)
      (fun k _ => Finset.sum_nonneg (fun d _ => by positivity))
      (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))

theorem target_lemma : lemma_w16_sum_sigma3_pos_spec := by
  intro n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact lt_of_lt_of_le (pow_pos hp _) (sum_ge_self_pow n hn)

#print axioms target_lemma

end CrowdSharp.Lemmas
