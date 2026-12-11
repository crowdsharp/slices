/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_kruskal_katona_local_lym_degree_shadow/ -/

import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Local LYM Double-Counting Shadow Inequality ((n − k + 1) |∂F| ≥ k |F|) (`lemma-kruskal-katona-local-lym-degree-shadow`): Every A ∈ F contains exactly k sets B ∈ ∂F of size k − 1, while each B ∈ ∂F extends to at most n − (k − 1) sets of size k in [n], proving k |F| ≤ (n − k + 1) |∂F|. -/
def lemma_kruskal_katona_local_lym_degree_shadow_spec : Prop :=
  ∀ (n k : ℕ) (F : Finset (Finset (Fin n))),
    1 ≤ k → k ≤ n →
    (∀ A ∈ F, A.card = k) →
    let shadow := (Finset.univ.powersetCard (k - 1)).filter (fun B => ∃ A ∈ F, B ⊆ A)
    k * F.card ≤ (n - k + 1) * shadow.card

theorem target_lemma : lemma_kruskal_katona_local_lym_degree_shadow_spec := by
  intro n k F hk _ hF
  dsimp only
  have hs : F.shadow = (Finset.univ.powersetCard (k-1)).filter (fun B => ∃ A ∈ F, B ⊆ A) := by
    ext B
    rw [Finset.mem_shadow_iff_exists_mem_card_add_one, Finset.mem_filter, Finset.mem_powersetCard]
    simp only [Finset.subset_univ, true_and]
    constructor
    · rintro ⟨A,hA,hBA,he⟩
      exact ⟨by rw [hF A hA] at he; omega, A,hA,hBA⟩
    · rintro ⟨hB,A,hA,hBA⟩
      exact ⟨A,hA,hBA,by rw [hF A hA,hB]; omega⟩
  have h := Finset.local_lubell_yamamoto_meshalkin_inequality_mul
    (show (F : Set (Finset (Fin n))).Sized k from hF)
  simpa [hs, Nat.mul_comm] using h

#print axioms target_lemma

end CrowdSharp.Lemmas
