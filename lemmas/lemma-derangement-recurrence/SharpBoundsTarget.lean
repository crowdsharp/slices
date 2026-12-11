import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_derangement_recurrence_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_derangement_recurrence_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-derangement-recurrence`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-derangement-recurrence/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Subfactorial Recurrence: !n = n · !(n-1) + (-1)^n -/
noncomputable def lemma_derangement_recurrence_spec : Prop :=
  ∀ n : ℕ,
    (∑ k ∈ Finset.range (n + 2), ((-1 : ℝ) ^ k) / (Nat.factorial k : ℝ)) -
    (∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ k) / (Nat.factorial k : ℝ)) =
      ((-1 : ℝ) ^ (n + 1)) / (Nat.factorial (n + 1) : ℝ)

theorem target_lemma : lemma_derangement_recurrence_spec := by
  intro n
  rw [Finset.sum_range_succ]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
