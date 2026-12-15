import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_sigma_over_totient_ge_one_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_sigma_over_totient_ge_one_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-sigma-over-totient-ge-one`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-sigma-over-totient-ge-one/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Divisor-to-Totient Ratio Lower Bound σ(n)/φ(n) ≥ 1. -/
noncomputable def lemma_w7_sigma_over_totient_ge_one_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (1 : ℝ) ≤ ((∑ d ∈ Nat.divisors n, d : ℕ) : ℝ) / (Nat.totient n : ℝ)

private theorem totient_le_divisor_sum (n : ℕ) (hn : 1 ≤ n) :
    Nat.totient n ≤ ∑ d ∈ Nat.divisors n, d := by
  have member := Nat.mem_divisors_self n (by omega)
  exact (Nat.totient_le n).trans
    (Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) member)

theorem target_lemma : lemma_w7_sigma_over_totient_ge_one_spec := by
  intro n hn
  have hp : (0 : ℝ) < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (show 0 < n by omega)
  apply (le_div_iff₀ hp).2
  rw [one_mul]
  exact_mod_cast totient_le_divisor_sum n hn

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
