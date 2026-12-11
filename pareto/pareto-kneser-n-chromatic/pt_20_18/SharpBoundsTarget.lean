import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Kneser Graph Frontier: Ground Set n vs. Chromatic Number χ(KG(n, 2)) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  5 ≤ x ∧ 3 ≤ y ∧ ∃ (n : ℕ), 5 ≤ n ∧ x ≤ (n : ℝ) ∧ ∀ (k : ℕ) (col : Finset (Fin n) → Fin k), (k : ℝ) < y → ∃ A B : Finset (Fin n), A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧ col A = col B

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

open Finset

private theorem addPartner {V : Type*} [DecidableEq V] {E : Finset V} {u : V}
    (hE : E.card = 2) (hu : u ∈ E) : ∃ v, u ≠ v ∧ E = {u,v} := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hE
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact ⟨b,hab,rfl⟩
  · exact ⟨a,hab.symm,pair_comm _ _⟩

private theorem intersectingFamily {V : Type*} [DecidableEq V]
    (F : Finset (Finset V))
    (hc : ∀ A ∈ F, A.card = 2)
    (hi : ∀ A ∈ F, ∀ B ∈ F, ¬Disjoint A B) :
    (∃ u, ∀ A ∈ F, u ∈ A) ∨ F.card ≤ 3 := by
  classical
  by_cases hstar : ∃ u, ∀ A ∈ F, u ∈ A
  · exact Or.inl hstar
  right
  by_cases hF : F.Nonempty
  · obtain ⟨A,hA⟩ := hF
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp (hc A hA)
    push_neg at hstar
    obtain ⟨B,hB,huB⟩ := hstar u
    obtain ⟨x,hx,hxB⟩ := Finset.not_disjoint_iff.mp (hi _ hA B hB)
    simp only [mem_insert, mem_singleton] at hx
    have hvB : v ∈ B := hx.resolve_left (fun h => huB (h ▸ hxB)) ▸ hxB
    obtain ⟨w,hvw,rfl⟩ := addPartner (hc B hB) hvB
    have huw : u ≠ w := fun h => huB (by simp [h])
    obtain ⟨D,hD,hvD⟩ := hstar v
    obtain ⟨a,ha,haD⟩ := Finset.not_disjoint_iff.mp (hi _ hA D hD)
    obtain ⟨b,hb,hbD⟩ := Finset.not_disjoint_iff.mp (hi _ hB D hD)
    simp only [mem_insert, mem_singleton] at ha hb
    have huD : u ∈ D := ha.resolve_right (fun h => hvD (h ▸ haD)) ▸ haD
    have hwD : w ∈ D := hb.resolve_left (fun h => hvD (h ▸ hbD)) ▸ hbD
    have heD : ({u,w} : Finset V) = D := by
      apply eq_of_subset_of_card_le
      · simp [insert_subset_iff, huD, hwD]
      · rw [hc D hD]
        simp [huw]
    have hf : F ⊆ ({u,v,w} : Finset V).powersetCard 2 := by
      intro E hE
      refine mem_powersetCard.mpr ⟨?_,hc E hE⟩
      intro t ht
      by_contra hnot
      obtain ⟨z,htz,rfl⟩ := addPartner (hc E hE) ht
      have nh : t ≠ u ∧ t ≠ v ∧ t ≠ w := by simpa using hnot
      have hz₁ : z = u ∨ z = v := by
        obtain ⟨e,he,he'⟩ := Finset.not_disjoint_iff.mp (hi _ hA _ hE)
        simp only [mem_insert, mem_singleton] at he he'
        rcases he' with rfl | rfl
        · exact (he.elim nh.1 nh.2.1).elim
        · exact he
      have hz₂ : z = v ∨ z = w := by
        obtain ⟨e,he,he'⟩ := Finset.not_disjoint_iff.mp (hi _ hB _ hE)
        simp only [mem_insert, mem_singleton] at he he'
        rcases he' with rfl | rfl
        · exact (he.elim nh.2.1 nh.2.2).elim
        · exact he
      have hz₃ : z = u ∨ z = w := by
        obtain ⟨e,he,he'⟩ := Finset.not_disjoint_iff.mp (hi _ hD _ hE)
        rw [← heD] at he
        simp only [mem_insert, mem_singleton] at he he'
        rcases he' with rfl | rfl
        · exact (he.elim nh.1 nh.2.2).elim
        · exact he
      grind
    exact (card_le_card hf).trans (by
      rw [card_powersetCard]
      simp [huv,huw,hvw])
  · simp [not_nonempty_iff_eq_empty.mp hF]

private theorem chooseExceedsTriangles (r : ℕ) : 3*r < (r+3).choose 2 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show r.succ+3 = (r+3)+1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
    change 3*r.succ < r+3 + (r+3).choose 2
    omega

private theorem kg2 {n k : ℕ} (hk : k+3 ≤ n) (col : Finset (Fin n) → Fin k) :
    ∃ A B : Finset (Fin n), A.card = 2 ∧ B.card = 2 ∧
      Disjoint A B ∧ col A = col B := by
  classical
  by_contra h
  let F (c : Fin k) := ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
    (fun A => col A = c)
  have hc : ∀ c, ∀ A ∈ F c, A.card = 2 := fun c A hA =>
    (mem_powersetCard.mp (mem_filter.mp hA).1).2
  have hi (c : Fin k) (A) (hA : A ∈ F c) (B) (hB : B ∈ F c) : ¬Disjoint A B := by
    intro hd
    exact h ⟨A,B,hc c A hA,hc c B hB,hd,(mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm⟩
  let star (c : Fin k) := ∃ u, ∀ A ∈ F c, u ∈ A
  let G := Finset.univ.filter star
  let T := (Finset.univ : Finset (Fin k)) \ G
  let center (c : {c // c ∈ G}) : Fin n := Classical.choose (mem_filter.mp c.property).2
  let H := G.attach.image center
  let V := (Finset.univ : Finset (Fin n)) \ H
  have hH : H.card ≤ G.card := by
    exact (card_image_le (s := G.attach) (f := center)).trans_eq card_attach
  have hV : V.card = n - H.card := by
    simp [V,card_sdiff_of_subset (subset_univ H)]
  have hT : T.card = k - G.card := by
    simp [T,card_sdiff_of_subset (subset_univ G)]
  have hGc : G.card ≤ k := by simpa using card_le_card (subset_univ G)
  have hsmall (c : Fin k) (hct : c ∈ T) : (F c).card ≤ 3 := by
    refine (intersectingFamily (F c) (hc c) (hi c)).resolve_left ?_
    intro hs
    exact (mem_sdiff.mp hct).2 (mem_filter.mpr ⟨mem_univ _,hs⟩)
  have hcolors : V.powersetCard 2 ⊆ T.biUnion F := by
    intro A hA
    have hAc : A ∈ F (col A) := by
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hA).2⟩,rfl⟩
    refine mem_biUnion.mpr ⟨col A, mem_sdiff.mpr ⟨mem_univ _,?_⟩, hAc⟩
    intro hg
    let c : {c // c ∈ G} := ⟨col A,hg⟩
    have hcenter : center c ∈ H :=
      mem_image.mpr ⟨c,mem_attach _ _,rfl⟩
    have hAc' : center c ∈ A :=
      Classical.choose_spec (mem_filter.mp hg).2 A hAc
    exact (mem_sdiff.mp ((mem_powersetCard.mp hA).1 hAc')).2 hcenter
  have hcount := (card_le_card hcolors).trans (card_biUnion_le_card_mul T F 3 hsmall)
  rw [card_powersetCard] at hcount
  have hsize : T.card+3 ≤ V.card := by omega
  have hlt := (chooseExceedsTriangles T.card).trans_le (Nat.choose_le_choose 2 hsize)
  omega

theorem target_point : pareto_pred (20) (18) := by
  refine ⟨by norm_num, by norm_num, 20, by decide, by norm_num, ?_⟩
  intro k col hk
  have hk' : k < 18 := by exact_mod_cast hk
  exact kg2 (by omega) col

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
