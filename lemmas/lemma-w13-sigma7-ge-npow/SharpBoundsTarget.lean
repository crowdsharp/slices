/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_sigma7_ge_npow/ -/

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

/-- σ_7(n) ≥ n^7 -/
noncomputable def lemma_w13_sigma7_ge_npow_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 7 ≤ ∑ d ∈ Nat.divisors n, (d : ℝ) ^ 7

private theorem self_pow_le_divisor_sum (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ 7 ≤ ∑ d ∈ Nat.divisors n, (d : ℝ) ^ 7 := by
  have hmem : n ∈ Nat.divisors n :=
    Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
  exact Finset.single_le_sum (s := Nat.divisors n) (f := fun d : ℕ => (d : ℝ) ^ 7)
    (fun d _ => by positivity) hmem

theorem target_lemma : lemma_w13_sigma7_ge_npow_spec := by
  exact self_pow_le_divisor_sum

#print axioms target_lemma

end CrowdSharp.Lemmas
