import BollobasSetPairsDag.Specs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Group.End

open scoped Classical

namespace BollobasSetPairsDag.DisjointPairSeparationPermCountWitness


theorem disjoint_pair_perm_cnt_ok : BollobasSetPairsDag.Specs.DisjointPairSeparationPermCountWitnessSpec := by
  classical
  intro N U V hUV
  let W := U ∪ V
  let cuts := W.powersetCard U.card
  let event (S T : Finset (Fin N)) : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter (fun π => ∀ a ∈ S, ∀ b ∈ T, π a < π b)
  let fibre (S : Finset (Fin N)) := event S (W \ S)
  have hUW : U ⊆ W := Finset.subset_union_left
  change (event U V).card * Nat.choose (U.card + V.card) U.card = N.factorial
  have comparable (S : Finset (Fin N)) (hS : S ∈ cuts) : (fibre S).card = (event U V).card := by
    have hSW : S ⊆ W := (Finset.mem_powersetCard.mp hS).1
    have hcS : S.card = U.card := (Finset.mem_powersetCard.mp hS).2
    let p (x : W) := x.val ∈ U
    let q (x : W) := x.val ∈ S
    let lift (A : Finset (Fin N)) (hA : A ⊆ W) : {x : W // x.val ∈ A} ≃ A :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun x => ⟨⟨x.val, hA x.property⟩, x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard : Fintype.card (Subtype p) = Fintype.card (Subtype q) :=
      (Fintype.card_congr (lift U hUW)).trans
        ((by simpa using hcS.symm : Fintype.card U = Fintype.card S).trans
          (Fintype.card_congr (lift S hSW)).symm)
    have hsum (r : W → Prop) [DecidablePred r] :
        Fintype.card (Subtype r) + Fintype.card {x : W // ¬r x} = Fintype.card W := by
      simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl r)
    obtain ⟨e₁⟩ := Fintype.card_eq.mp hcard
    obtain ⟨e₂⟩ := Fintype.card_eq.mp (show
        Fintype.card {x : W // ¬p x} = Fintype.card {x : W // ¬q x} by
      have hp := hsum p
      have hq := hsum q
      omega)
    let e : Equiv.Perm W := (Equiv.sumCompl p).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl q))
    have emap (x : W) : p x ↔ q (e x) := by
      change p x ↔ q ((Equiv.sumCompl q) ((Equiv.sumCongr e₁ e₂) ((Equiv.sumCompl p).symm x)))
      by_cases hx : p x
      · rw [Equiv.sumCompl_symm_apply_of_pos hx]
        exact ⟨fun _ => (e₁ ⟨x, hx⟩).property, fun _ => hx⟩
      · rw [Equiv.sumCompl_symm_apply_of_neg hx]
        exact ⟨fun h => (hx h).elim, fun h => ((e₂ ⟨x, hx⟩).property h).elim⟩
    let σ : Equiv.Perm (Fin N) := Equiv.Perm.ofSubtype e
    have h₁ (x : Fin N) : x ∈ U ↔ σ x ∈ S := by
      by_cases hx : x ∈ W
      · rw [show σ x = (e ⟨x, hx⟩).val from Equiv.Perm.ofSubtype_apply_of_mem e hx]
        exact emap ⟨x, hx⟩
      · rw [show σ x = x from Equiv.Perm.ofSubtype_apply_of_not_mem e hx]
        exact ⟨fun h => (hx (hUW h)).elim, fun h => (hx (hSW h)).elim⟩
    have h₂ (x : Fin N) : x ∈ V ↔ σ x ∈ W \ S := by
      rw [Finset.mem_sdiff, show σ x ∈ W ↔ x ∈ W from Equiv.Perm.ofSubtype_apply_mem_iff_mem e x,
        ← h₁ x]
      exact ⟨fun hx => ⟨Finset.mem_union.mpr (Or.inr hx), fun hu => Finset.disjoint_left.mp hUV hu hx⟩,
        fun h => (Finset.mem_union.mp h.1).resolve_left h.2⟩
    refine Finset.card_bij' (fun π _ => σ.trans π) (fun π _ => σ.symm.trans π) ?_ ?_ ?_ ?_
    · intro π hπ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact fun a ha b hb => (Finset.mem_filter.mp hπ).2 _ ((h₁ a).mp ha) _ ((h₂ b).mp hb)
    · intro π hπ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro a ha b hb
      have ha' : σ.symm a ∈ U := (h₁ _).mpr (by simpa using ha)
      have hb' : σ.symm b ∈ V := (h₂ _).mpr (by simpa using hb)
      exact (Finset.mem_filter.mp hπ).2 _ ha' _ hb'
    · intro π _
      apply Equiv.ext
      intro x
      change π (σ (σ.symm x)) = π x
      simp
    · intro π _
      apply Equiv.ext
      intro x
      change π (σ.symm (σ x)) = π x
      simp
  have covers (π : Equiv.Perm (Fin N)) : ∃ S ∈ cuts, π ∈ fibre S := by
    let I := W.map π.toEmbedding
    have hI : I.card = W.card := Finset.card_map _
    let o := I.orderIsoOfFin hI
    let e : Fin W.card ↪ Fin N :=
      ⟨fun i => π.symm (o i).val, fun _ _ h => o.injective (Subtype.ext (π.symm.injective h))⟩
    have he (i : Fin W.card) : π (e i) = (o i).val := π.apply_symm_apply _
    have imageW (i : Fin W.card) : e i ∈ W := by
      obtain ⟨a, ha, hEq⟩ := Finset.mem_map.mp (o i).property
      have hae : a = e i := π.injective (hEq.trans (he i).symm)
      exact hae ▸ ha
    have preimageW (x : Fin N) (hx : x ∈ W) : ∃ i, e i = x := by
      let y : I := ⟨π x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
      refine ⟨o.symm y, π.injective ?_⟩
      rw [he]
      exact congrArg Subtype.val (o.apply_symm_apply y)
    let slots := (Finset.univ : Finset (Fin W.card)).filter (fun i => i.val < U.card)
    let S := slots.map e
    have hS : S ⊆ W := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact imageW i
    have hc : S.card = U.card := by
      rw [Finset.card_map]
      exact Fin.card_filter_val_lt.trans (Nat.min_eq_right (Finset.card_le_card hUW))
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨hS, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨hbW, hbS⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨j, rfl⟩ := preimageW b hbW
    have hj : ¬ j.val < U.card := fun hj => hbS
      (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
    have hi' := (Finset.mem_filter.mp hi).2
    have hij : i < j := by
      change i.val < j.val
      omega
    rw [he, he]
    exact o.strictMono hij
  have hdisj : (cuts : Set (Finset (Fin N))).PairwiseDisjoint fibre := by
    intro S hS T hT hne
    have hs := Finset.mem_powersetCard.mp (show S ∈ cuts from hS)
    have ht := Finset.mem_powersetCard.mp (show T ∈ cuts from hT)
    have hST : ¬ S ⊆ T := fun h => hne (Finset.eq_of_subset_of_card_le h (by omega))
    have hTS : ¬ T ⊆ S := fun h => hne (Finset.eq_of_subset_of_card_le h (by omega)).symm
    obtain ⟨a, ha, ha'⟩ := Finset.not_subset.mp hST
    obtain ⟨b, hb, hb'⟩ := Finset.not_subset.mp hTS
    apply Finset.disjoint_left.mpr
    intro π hπ hπ'
    have hab := (Finset.mem_filter.mp hπ).2 a ha b (Finset.mem_sdiff.mpr ⟨ht.1 hb, hb'⟩)
    have hba := (Finset.mem_filter.mp hπ').2 b hb a (Finset.mem_sdiff.mpr ⟨hs.1 ha, ha'⟩)
    exact (lt_asymm hab hba)
  have huniv : cuts.biUnion fibre = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro π
    obtain ⟨S, hS, hπ⟩ := covers π
    exact Finset.mem_biUnion.mpr ⟨S, hS, hπ⟩
  have hc : cuts.card = Nat.choose (U.card + V.card) U.card := by
    change (W.powersetCard U.card).card = _
    rw [Finset.card_powersetCard, show W.card = U.card + V.card from Finset.card_union_of_disjoint hUV]
  calc
    _ = cuts.card * (event U V).card := by rw [hc, Nat.mul_comm]
    _ = (∑ _ ∈ cuts, (event U V).card) := by simp
    _ = ∑ S ∈ cuts, (fibre S).card := Finset.sum_congr rfl (fun S hS => (comparable S hS).symm)
    _ = (cuts.biUnion fibre).card := (Finset.card_biUnion hdisj).symm
    _ = _ := by rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

end BollobasSetPairsDag.DisjointPairSeparationPermCountWitness
