import BollobasEldridgePackDag.Specs
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Basic

open scoped Classical

namespace BollobasEldridgePackDag.SauerSpencerTwoD1D2LtNEliminator


theorem sauer_spencer_pack_ok : BollobasEldridgePackDag.Specs.SauerSpencerTwoD1D2LtNEliminatorSpec := by
  classical
  intro n d₁ d₂ _ hn G H _ _ hG hH
  let clash (σ : Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2 ∧ H.Adj (σ p.1) (σ p.2))
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun τ => (clash τ).card)
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  refine ⟨σ, ?_⟩
  intro u v huv hconf
  let Q (a : Fin n) := Finset.univ.filter (fun b => H.Adj (σ a) (σ b))
  have memQ (a b : Fin n) : b ∈ Q a ↔ H.Adj (σ a) (σ b) := by simp [Q]
  have boundQ (a : Fin n) : (Q a).card ≤ d₂ := by
    have he : (Q a).map σ.toEmbedding = H.neighborFinset (σ a) := by
      ext b
      rw [SimpleGraph.mem_neighborFinset]
      constructor
      · intro hm
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hm
        exact (memQ a z).mp hz
      · intro hab
        exact Finset.mem_map.mpr ⟨σ.symm b, (memQ a _).mpr (by simpa using hab), by simp⟩
    rw [← Finset.card_map σ.toEmbedding, he, SimpleGraph.card_neighborFinset_eq_degree]
    exact hH _
  let B₁ := (G.neighborFinset u).biUnion Q
  let B₂ := (Q u).biUnion (fun a => G.neighborFinset a)
  have c₁ : B₁.card ≤ d₁ * d₂ :=
    (Finset.card_biUnion_le_card_mul _ _ _ (fun a _ => boundQ a)).trans
      (Nat.mul_le_mul_right _ (hG u))
  have c₂ : B₂.card ≤ d₁ * d₂ := by
    rw [Nat.mul_comm]
    exact (Finset.card_biUnion_le_card_mul _ _ _ (fun a _ => hG a)).trans
      (Nat.mul_le_mul_right _ (boundQ u))
  have hu₁ : u ∈ B₁ :=
    Finset.mem_biUnion.mpr ⟨v, (G.mem_neighborFinset _ _).mpr huv, (memQ _ _).mpr hconf.symm⟩
  have hu₂ : u ∈ B₂ :=
    Finset.mem_biUnion.mpr ⟨v, (memQ _ _).mpr hconf, (G.mem_neighborFinset _ _).mpr huv.symm⟩
  let bad := insert v (B₁ ∪ B₂.erase u)
  have hcard : bad.card ≤ 2 * d₁ * d₂ := by
    have h := (Finset.card_insert_le v _).trans (Nat.succ_le_succ (Finset.card_union_le B₁ (B₂.erase u)))
    rw [Finset.card_erase_of_mem hu₂] at h
    have hp := Finset.card_pos.mpr ⟨u, hu₂⟩
    change (insert v (B₁ ∪ B₂.erase u)).card ≤ _
    rw [Nat.mul_assoc, two_mul]
    omega
  obtain ⟨x, _, hxbad⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := (Finset.univ : Finset (Fin n))) (by simpa using hcard.trans_lt hn)
  have hxu : x ≠ u := fun he => hxbad (Finset.mem_insert_of_mem (Finset.mem_union_left _ (he ▸ hu₁)))
  have hxv : x ≠ v := fun he => hxbad (he ▸ Finset.mem_insert_self _ _)
  have hx₁ : x ∉ B₁ := fun hx => hxbad (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
  have hx₂ : x ∉ B₂ := fun hx => hxbad
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxu, hx⟩)))
  let τ := (Equiv.swap u x).trans σ
  have tu : τ u = σ x := by simp [τ]
  have tx : τ x = σ u := by simp [τ]
  have ts (z : Fin n) (hz₁ : z ≠ u) (hz₂ : z ≠ x) : τ z = σ z := by
    simp [τ, Equiv.swap_apply_of_ne_of_ne hz₁ hz₂]
  have awayU (z : Fin n) (hz₁ : z ≠ u) (hz₂ : z ≠ x) :
      ¬ (G.Adj u z ∧ H.Adj (τ u) (τ z)) := by
    rintro ⟨hp, hq⟩
    rw [tu, ts z hz₁ hz₂] at hq
    exact hx₁ (Finset.mem_biUnion.mpr ⟨z, (G.mem_neighborFinset _ _).mpr hp,
      (memQ _ _).mpr hq.symm⟩)
  have awayX (z : Fin n) (hz₁ : z ≠ u) (hz₂ : z ≠ x) :
      ¬ (G.Adj x z ∧ H.Adj (τ x) (τ z)) := by
    rintro ⟨hp, hq⟩
    rw [tx, ts z hz₁ hz₂] at hq
    exact hx₂ (Finset.mem_biUnion.mpr ⟨z, (memQ _ _).mpr hq,
      (G.mem_neighborFinset _ _).mpr hp.symm⟩)
  have hsub : clash τ ⊆ clash σ := by
    rintro ⟨a,b⟩ hab
    obtain ⟨hp, hq⟩ := (Finset.mem_filter.mp hab).2
    have hq' : H.Adj (σ a) (σ b) := by
      by_cases ha : a = u
      · subst a
        by_cases hb : b = u
        · exact (hp.ne hb.symm).elim
        · by_cases hb' : b = x
          · subst b
            rw [tu, tx] at hq
            exact hq.symm
          · exact (awayU b hb hb' ⟨hp, hq⟩).elim
      · by_cases ha' : a = x
        · subst a
          by_cases hb : b = u
          · subst b
            rw [tx, tu] at hq
            exact hq.symm
          · by_cases hb' : b = x
            · exact (hp.ne hb'.symm).elim
            · exact (awayX b hb hb' ⟨hp, hq⟩).elim
        · by_cases hb : b = u
          · subst b
            exact (awayU a ha ha' ⟨hp.symm, hq.symm⟩).elim
          · by_cases hb' : b = x
            · subst b
              exact (awayX a ha ha' ⟨hp.symm, hq.symm⟩).elim
            · rwa [ts a ha ha', ts b hb hb'] at hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hq'⟩
  have hold : (u,v) ∈ clash σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hconf⟩
  have hnew : (u,v) ∉ clash τ := fun h => awayU v huv.ne.symm hxv.symm (Finset.mem_filter.mp h).2
  have hlt : (clash τ).card < (clash σ).card :=
    Finset.card_lt_card (Finset.ssubset_iff_exists_subset_erase.mpr
      ⟨(u,v), hold, Finset.subset_erase.mpr ⟨hsub, hnew⟩⟩)
  exact (not_lt_of_ge (hmin τ (Finset.mem_univ _))) hlt

end BollobasEldridgePackDag.SauerSpencerTwoD1D2LtNEliminator
