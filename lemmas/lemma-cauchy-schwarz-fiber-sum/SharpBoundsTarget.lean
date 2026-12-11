/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_cauchy_schwarz_fiber_sum/ -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Loomis–Whitney Fiber Sum Cauchy–Schwarz Slicing Lemma (`lemma-cauchy-schwarz-fiber-sum`): Standalone finite Cauchy–Schwarz fiber aggregation step combining 2D slice bounds |S_z| ≤ A_z B_z across coordinate z. -/
def lemma_cauchy_schwarz_fiber_sum_spec : Prop :=
  ∀ (k P : ℕ) (s a b : Fin k → ℕ),
    (∀ z : Fin k, (s z) ^ 2 ≤ P * a z * b z) →
    (∑ z : Fin k, s z) ^ 2 ≤ P * (∑ z : Fin k, a z) * (∑ z : Fin k, b z)

theorem target_lemma : lemma_cauchy_schwarz_fiber_sum_spec := by
  intro k P s a b h
  simpa only [← Finset.mul_sum] using
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℕ) Finset.univ
      (r := s) (f := fun z => P*a z) (g := b)
      (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) (fun z _ => h z)

#print axioms target_lemma

end CrowdSharp.Lemmas
