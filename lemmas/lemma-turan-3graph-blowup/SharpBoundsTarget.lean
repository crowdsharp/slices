import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_turan_3graph_blowup_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_turan_3graph_blowup_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-turan-3graph-blowup`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-turan-3graph-blowup/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Turán's 3-Part Balanced Blowup Is K_4^{(3)}-Free -/
noncomputable def lemma_turan_3graph_blowup_spec : Prop :=
  ∀ (n : ℕ) (part : Fin n → Fin 3) (Q : Finset (Fin n)),
    Q.card = 4 → ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ part x = part y

theorem target_lemma : lemma_turan_3graph_blowup_spec := by
  classical
  intro n part Q hQ
  by_contra h
  have hinj : Set.InjOn part (↑Q : Set (Fin n)) := by
    intro x hx y hy he
    by_contra hne
    exact h ⟨x, hx, y, hy, hne, he⟩
  have hle := Finset.card_le_card (Finset.subset_univ (Q.image part))
  rw [Finset.card_image_of_injOn hinj, hQ, Finset.card_univ, Fintype.card_fin] at hle
  norm_num at hle

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
