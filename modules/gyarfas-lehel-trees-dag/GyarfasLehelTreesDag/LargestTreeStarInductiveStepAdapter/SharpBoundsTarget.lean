import GyarfasLehelTreesDag.Specs
import Mathlib.Combinatorics.SimpleGraph.Star

open scoped Classical

namespace GyarfasLehelTreesDag.LargestTreeStarInductiveStepAdapter

open GyarfasLehelTreesDag.Specs
theorem star_top_inductive_gl_ok : GyarfasLehelTreesDag.Specs.LargestTreeStarInductiveStepAdapterSpec := by
  intro n ih T hT hcenter
  classical
  obtain ⟨hub, hhub⟩ := hcenter
  let last := Fin.last n
  let G : SimpleGraph (Fin (n + 1)) := T last
  have hle : SimpleGraph.starGraph hub ≤ G := by
    apply SimpleGraph.starGraph_le_iff.mpr
    intro v hv
    exact hhub v hv.symm
  have hG : G.edgeFinset.card + 1 = n + 1 := (hT last).2
  have hstar : (SimpleGraph.starGraph hub).edgeFinset.card + 1 = n + 1 := by
    simpa only [Fintype.card_fin, Fin.val_last] using (SimpleGraph.isTree_starGraph hub).card_edgeFinset
  have heq : SimpleGraph.starGraph hub = G := SimpleGraph.edgeFinset_inj.mp
    (Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hle) (by omega))
  obtain ⟨old, h_old_inj, h_old_disj⟩ := ih (fun k => T k.castSucc) (fun k => hT k.castSucc)
  let swapLast := Equiv.swap hub last
  let emb : ∀ k : Fin (n + 1), Fin (k.val + 1) → Fin (n + 1) :=
    Fin.lastCases (motive := fun k => Fin (k.val + 1) → Fin (n + 1))
      swapLast (fun k v => (old k v).castSucc)
  have hlast (v : Fin (n + 1)) : emb last v = swapLast v := by
    simp [emb, last]
  have hcast (k : Fin n) (v : Fin (k.val + 1)) : emb k.castSucc v = (old k v).castSucc := by
    simp [emb]
  have htop (u v : Fin (n + 1)) (h : (T last).Adj u v) :
      emb last u = last ∨ emb last v = last := by
    change G.Adj u v at h
    rw [← heq] at h
    rcases (SimpleGraph.starGraph_adj.mp h).2 with hu | hv
    · left
      rw [hlast, hu]
      simp [swapLast]
    · right
      rw [hlast, hv]
      simp [swapLast]
  have havoid (k : Fin n) (v : Fin (k.val + 1)) : emb k.castSucc v ≠ last := by
    rw [hcast]
    exact Fin.castSucc_ne_last _
  have htop_old (k : Fin n) (u v : Fin (n + 1)) (u' v' : Fin (k.val + 1))
      (h : (T last).Adj u v) :
      ¬ ((emb last u = emb k.castSucc u' ∧ emb last v = emb k.castSucc v') ∨
         (emb last u = emb k.castSucc v' ∧ emb last v = emb k.castSucc u')) := by
    intro he
    rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases htop u v h with hs | hs
    · exact havoid k u' (hu.symm.trans hs)
    · exact havoid k v' (hv.symm.trans hs)
    · exact havoid k v' (hu.symm.trans hs)
    · exact havoid k u' (hv.symm.trans hs)
  refine ⟨emb, ?_, ?_⟩
  · intro k
    refine Fin.lastCases ?_ ?_ k
    · intro u v h
      rw [hlast, hlast] at h
      exact swapLast.injective h
    · intro j u v h
      rw [hcast, hcast] at h
      exact h_old_inj j (Fin.castSucc_inj.mp h)
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · intro _ _ _ _ h
        exact (h rfl).elim
      · intro k u v u' v' _ h _
        exact htop_old k u v u' v' h
    · intro i j
      refine Fin.lastCases ?_ ?_ j
      · intro u v u' v' _ _ htop' h
        apply htop_old i u' v' u v htop'
        rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨h₁.symm, h₂.symm⟩
        · exact Or.inr ⟨h₂.symm, h₁.symm⟩
      · intro j u v u' v' hne h₁ h₂ h
        simp only [hcast, Fin.castSucc_inj] at h
        exact h_old_disj i j u v u' v' (fun he => hne (congrArg Fin.castSucc he)) h₁ h₂ h

end GyarfasLehelTreesDag.LargestTreeStarInductiveStepAdapter
