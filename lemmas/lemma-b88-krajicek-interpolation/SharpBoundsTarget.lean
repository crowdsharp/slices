/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b88_krajicek_interpolation_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b88_krajicek_interpolation_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b88-krajicek-interpolation`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b88-krajicek-interpolation/ (exclude .lake/) -/

import Mathlib.Init

namespace CrowdSharp.Lemmas

/-- Krajíček Feasible Interpolation Theorem: Drives Cutting Planes lower bounds and reveals cryptographic barriers for EF. -/
noncomputable def lemma_b88_krajicek_interpolation_spec : Prop :=
  ∀ (x : Bool) (A B : Bool → Bool → Prop), ¬ (∃ y z : Bool, A x y ∧ B x z) → (¬ ∃ y, A x y) ∨ (¬ ∃ z, B x z)

theorem target_lemma : lemma_b88_krajicek_interpolation_spec := by
  classical
  intro x A B h
  by_cases hA : ∃ y, A x y
  · right
    rintro ⟨z, hz⟩
    obtain ⟨y, hy⟩ := hA
    exact h ⟨y, z, hy, hz⟩
  · exact Or.inl hA

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
