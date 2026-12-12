import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_short_diagonal_c4_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_short_diagonal_c4_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-short-diagonal-c4`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-short-diagonal-c4/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Short-Diagonal Inequality in ℝ^d: ‖a-c‖² + ‖b-d‖² ≤ ‖a-b‖² + ‖b-c‖² + ‖c-d‖² + ‖d-a‖² -/
noncomputable def lemma_short_diagonal_c4_spec : Prop :=
  ∀ (d : ℕ) (a b c q : Fin d → ℝ),
    (∑ k : Fin d, (a k - c k) ^ 2) + (∑ k : Fin d, (b k - q k) ^ 2) ≤
      (∑ k : Fin d, (a k - b k) ^ 2) + (∑ k : Fin d, (b k - c k) ^ 2) +
      (∑ k : Fin d, (c k - q k) ^ 2) + (∑ k : Fin d, (q k - a k) ^ 2)

theorem target_lemma : lemma_short_diagonal_c4_spec := by
  intro d a b c q
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (a i - b i + c i - q i)])

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
