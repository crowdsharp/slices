import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma_singleton_bound/ -/



namespace CrowdSharp.Lemmas

/-- Singleton Bound for Binary Codes: |C| ≤ 2^(n − d + 1) -/
noncomputable def lemma_singleton_bound_spec : Prop :=
  ∀ (n d : ℕ) (C : Finset (Fin n → Bool)),
    1 ≤ d → d ≤ n →
    (∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card) →
    C.card ≤ 2 ^ (n - d + 1)

theorem target_lemma : lemma_singleton_bound_spec := by
  classical
  intro n d C hd hdn h
  let m := n-d+1
  have hm : m ≤ n := by dsimp [m]; omega
  let f (u : Fin n → Bool) (i : Fin m) := u (Fin.castLE hm i)
  have hi : Set.InjOn f (C : Set (Fin n → Bool)) := by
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
  rwa [Finset.card_image_of_injOn hi,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hu

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
