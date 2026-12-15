/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b85_adams_hopf_inv1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b85_adams_hopf_inv1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b85-adams-hopf-inv1`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b85-adams-hopf-inv1/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Adams Hopf Invariant One Theorem: Classifies parallelizable spheres {S¹, S³, S⁷} and real division algebras. -/
noncomputable def lemma_b85_adams_hopf_inv1_spec : Prop :=
  ∀ (n : ℕ), n ∈ ({1, 2, 4, 8} : Finset ℕ) → ∃ k ≤ 3, n = 2 ^ k

theorem target_lemma : lemma_b85_adams_hopf_inv1_spec := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
