import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_sigma_ge_totient_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_sigma_ge_totient_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-sigma-ge-totient`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-sigma-ge-totient/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Divisor Sum Dominates Totient σ(n) ≥ φ(n). -/
noncomputable def lemma_w7_sigma_ge_totient_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nat.totient n ≤ ∑ d ∈ Nat.divisors n, d

private theorem totient_le_divisor_sum (n : ℕ) (hn : 1 ≤ n) :
    Nat.totient n ≤ ∑ d ∈ Nat.divisors n, d := by
  have member := Nat.mem_divisors_self n (by omega)
  exact (Nat.totient_le n).trans
    (Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) member)

theorem target_lemma : lemma_w7_sigma_ge_totient_spec := by
  exact totient_le_divisor_sum

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
