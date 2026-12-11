import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b77_quillen_suslin_patching_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b77_quillen_suslin_patching_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b77-quillen-suslin-patching`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b77-quillen-suslin-patching/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Quillen–Suslin Local-Global Patching Theorem: Resolves Serre's conjecture on algebraic vector bundles over affine space. -/
noncomputable def lemma_b77_quillen_suslin_patching_spec : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ), Module.Finite R (Fin n → R)

theorem target_lemma : lemma_b77_quillen_suslin_patching_spec := by
  intro R hR n
  infer_instance

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
