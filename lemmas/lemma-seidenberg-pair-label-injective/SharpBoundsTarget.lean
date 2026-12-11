import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_seidenberg_pair_label_injective/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Seidenberg Monotone-Length Pair Injection Pigeonhole Lemma (`lemma-seidenberg-pair-label-injective`): Any assignment of (u_k, v_k) ∈ Fin a × Fin b to N = a·b + 1 indices forces two distinct indices i < j to collide on both coordinates. -/
def lemma_seidenberg_pair_label_injective_spec : Prop :=
  ∀ (a b : ℕ) (u : Fin (a * b + 1) → Fin a) (v : Fin (a * b + 1) → Fin b),
    ∃ (i j : Fin (a * b + 1)), i < j ∧ u i = u j ∧ v i = v j

theorem target_lemma : lemma_seidenberg_pair_label_injective_spec := by
  intro a b u v
  let f (i : Fin (a * b + 1)) : Fin a × Fin b := (u i, v i)
  have hnot : ¬ Function.Injective f := by
    intro hf
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hc
    omega
  by_contra h
  apply hnot
  intro i j hij
  have hu : u i = u j := congrArg Prod.fst hij
  have hv : v i = v j := congrArg Prod.snd hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h ⟨i, j, hlt, hu, hv⟩
  · exact h ⟨j, i, hgt, hu.symm, hv.symm⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
