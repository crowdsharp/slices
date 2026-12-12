import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_greedy_coloring_step_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_greedy_coloring_step_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-greedy-coloring-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-greedy-coloring-step/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Greedy Coloring Extension Step: Unused Color Always Exists among Δ + 1 Colors -/
noncomputable def lemma_greedy_coloring_step_spec : Prop :=
  ∀ (Δ : ℕ) (S : Finset (Fin (Δ + 1))), S.card ≤ Δ → ∃ c : Fin (Δ + 1), c ∉ S

theorem target_lemma : lemma_greedy_coloring_step_spec := by
  intro Δ S hS
  by_contra! h
  have hEq : S = Finset.univ := Finset.ext (fun x => by simp only [h x, Finset.mem_univ])
  rw [hEq, Finset.card_univ, Fintype.card_fin] at hS
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
