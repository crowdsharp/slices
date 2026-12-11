/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_ttc_first_cycle_strict_core_rigidity/ -/

import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fin.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Roth–Postlewaite Round-1 Rigidity Lemma: Any Top Cycle C₁ Where Every Agent Gets Global Rank-0 House Is Forced in Every Strict-Core Allocation (`lemma-ttc-first-cycle-strict-core-rigidity`): Because rank 0 is each agent i ∈ C₁'s unique global #1 house, rk_i(τ₁(i)) = 0 ≤ rk_i(σ(i)) holds automatically for every permutation σ, so strict-core non-blocking on S = C₁ forces σ(i) = τ₁(i) on all of C₁! -/
def lemma_ttc_first_cycle_strict_core_rigidity_spec : Prop :=
  ∀ (n : ℕ) (rk : Fin n → Equiv.Perm (Fin n)) (σ τ₁ : Equiv.Perm (Fin n)) (C₁ : Finset (Fin n)),
    C₁.Nonempty →
    (∀ i ∈ C₁, τ₁ i ∈ C₁ ∧ (rk i (τ₁ i)).val = 0) →
    (∀ (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n)),
      S.Nonempty → (∀ i ∈ S, τ i ∈ S) → (∀ i ∈ S, rk i (τ i) ≤ rk i (σ i)) → (∀ i ∈ S, τ i = σ i)) →
    ∀ i ∈ C₁, σ i = τ₁ i

theorem target_lemma : lemma_ttc_first_cycle_strict_core_rigidity_spec := by
  intro n rk σ τ S hS hτ hcore i hi
  symm
  apply hcore S τ hS (fun i hi => (hτ i hi).1) _ i hi
  intro i hi
  exact Fin.le_def.2 (by rw [(hτ i hi).2]; exact Nat.zero_le _)

#print axioms target_lemma

end CrowdSharp.Lemmas
