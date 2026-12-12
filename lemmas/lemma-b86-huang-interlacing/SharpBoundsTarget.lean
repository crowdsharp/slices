/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b86_huang_interlacing_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b86_huang_interlacing_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b86-huang-interlacing`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b86-huang-interlacing/ (exclude .lake/) -/

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Basic

namespace CrowdSharp.Lemmas

/-- Huang Signed-Hypercube Cauchy Interlacing Lemma: Two-page spectral resolution of the Sensitivity Conjecture. -/
noncomputable def lemma_b86_huang_interlacing_spec : Prop :=
  ∀ (S : Finset (Fin 3 → Bool)), 4 < S.card → ∃ x ∈ S, 2 ≤ (Finset.univ.filter (fun i : Fin 3 => Function.update x i (!x i) ∈ S)).card

theorem target_lemma : lemma_b86_huang_interlacing_spec := by
  unfold lemma_b86_huang_interlacing_spec
  decide +kernel

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
