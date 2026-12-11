import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b81_singleton_mds_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b81_singleton_mds_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b81-singleton-mds`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b81-singleton-mds/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Singleton Upper Bound for MDS Codes: Achieved with equality by Reed–Solomon codes. -/
noncomputable def lemma_b81_singleton_mds_spec : Prop :=
  ∀ (q n d : ℕ) (C : Finset (Fin n → Fin q)), 1 ≤ q → 1 ≤ d → d ≤ n → (∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ (Finset.univ.filter (fun i => u i ≠ v i)).card) → C.card ≤ q ^ (n - d + 1)

theorem target_lemma : lemma_b81_singleton_mds_spec := by
  classical
  intro q n d C hq hd hdn h
  let m := n-d+1
  have hm : m ≤ n := by dsimp [m]; omega
  let f (u : Fin n → Fin q) (i : Fin m) := u (Fin.castLE hm i)
  have hi : Set.InjOn f (C : Set (Fin n → Fin q)) := by
    intro u hu v hv he
    by_contra hn
    have hdist := h u hu v hv hn
    have hs : (Finset.univ.filter (fun i : Fin n => u i ≠ v i)) ⊆
        (Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < m)) := by
      intro i hit
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i,fun hi => ?_⟩
      exact (Finset.mem_filter.mp hit).2 (congrFun he ⟨i.val,hi⟩)
    have hc := Finset.card_le_card hs
    have hlt : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < m)).card = m := by
      rw [Fin.card_filter_val_lt,Nat.min_eq_right hm]
    have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => (i : ℕ) < m)
    rw [hlt,Finset.card_univ,Fintype.card_fin] at hp
    have hm' : m = n-d+1 := rfl
    omega
  have hu := (C.image f).card_le_univ
  rwa [Finset.card_image_of_injOn hi,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hu

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
