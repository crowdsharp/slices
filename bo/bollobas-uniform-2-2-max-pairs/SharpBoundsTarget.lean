/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BollobasUniform22MaxPairsBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BollobasUniform22MaxPairsBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bo/bollobas-uniform-2-2-max-pairs/ (exclude .lake/) -/

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Dimension-Free Maximum Number of Cross-Intersecting (2, 2)-Set Pairs in Any Universe N (m ≤ C = 6) (`bollobas-uniform-2-2-max-pairs`):
    Exact dimension-free cap C = 6 on the number of cross-intersecting disjoint (2,2)-set pairs. -/
def BollobasUniform22MaxPairsBound (C : ℝ) : Prop :=
  ∀ (N m : ℕ) (A B : Fin m → Finset (Fin N)),
    (∀ i : Fin m, (A i).card = 2 ∧ (B i).card = 2 ∧ Disjoint (A i) (B i)) →
    (∀ i j : Fin m, i ≠ j → ((A i) ∩ (B j)).Nonempty) →
    (m : ℝ) ≤ C

private def separated {N : ℕ} (A B : Finset (Fin N)) (π : Equiv.Perm (Fin N)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, π a < π b

private noncomputable def event {N : ℕ} (A B : Finset (Fin N)) :
    Finset (Equiv.Perm (Fin N)) := Finset.univ.filter (separated A B)

private theorem mem_event {N : ℕ} {A B : Finset (Fin N)} {π : Equiv.Perm (Fin N)} :
    π ∈ event A B ↔ separated A B π := by simp [event]

private theorem initial_subset {N : ℕ} (U : Finset (Fin N)) (a : ℕ) (ha : a ≤ U.card)
    (π : Equiv.Perm (Fin N)) :
    ∃ T ∈ U.powersetCard a, separated T (U \ T) π := by
  let V := U.image π
  have hv : V.card = U.card := Finset.card_image_of_injective _ π.injective
  let p := V.orderIsoOfFin hv
  let e (i : Fin U.card) : Fin N := π.symm (p i).val
  have he : Function.Injective e := π.symm.injective.comp (Subtype.val_injective.comp p.injective)
  have hem (i) : e i ∈ U := by
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.1 (p i).property
    change π.symm (p i).val ∈ U
    rwa [← heq, Equiv.symm_apply_apply]
  have heπ (i) : π (e i) = (p i).val := π.apply_symm_apply _
  let T : Finset (Fin N) := Finset.univ.image (fun i : Fin a => e (Fin.castLE ha i))
  have ht : T ⊆ U := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact hem _
  have hcard : T.card = a := by
    unfold T
    have hini : Function.Injective (fun i : Fin a => e (Fin.castLE ha i)) :=
      fun _ _ h => Fin.ext (congrArg (fun x : Fin U.card => x.val) (he h))
    rw [Finset.card_image_of_injective _ hini]
    simp
  refine ⟨T, Finset.mem_powersetCard.2 ⟨ht,hcard⟩, ?_⟩
  intro x hx y hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
  have hY : π y ∈ V := Finset.mem_image_of_mem _ (Finset.mem_sdiff.1 hy).1
  let j := p.symm ⟨π y, hY⟩
  have hye : e j = y := by simp [e,j]
  have hj : a ≤ j.val := by
    by_contra! hj
    apply (Finset.mem_sdiff.1 hy).2
    refine Finset.mem_image.2 ⟨⟨j.val,hj⟩, Finset.mem_univ _, ?_⟩
    have hj' : Fin.castLE ha (⟨j.val,hj⟩ : Fin a) = j := Fin.ext rfl
    rw [hj', hye]
  rw [← hye, heπ, heπ]
  exact p.strictMono (show (Fin.castLE ha i).val < j.val from i.isLt.trans_le hj)

private noncomputable def splitUnion {N : ℕ} (A B : Finset (Fin N)) (h : Disjoint A B) :
    ↥(A ∪ B) ≃ A ⊕ B :=
  (Equiv.subtypeEquivRight (fun _ => Finset.mem_union)).trans
    (Equiv.Set.union (by simpa using h))

private theorem splitUnion_left {N : ℕ} {A B : Finset (Fin N)} (h : Disjoint A B)
    (x : A) : ((splitUnion A B h).symm (Sum.inl x)).val = x.val := rfl

private theorem splitUnion_right {N : ℕ} {A B : Finset (Fin N)} (h : Disjoint A B)
    (x : B) : ((splitUnion A B h).symm (Sum.inr x)).val = x.val := rfl

private theorem events_equal {N : ℕ} (A B T : Finset (Fin N)) (hAB : Disjoint A B)
    (hT : T ⊆ A ∪ B) (hc : T.card = A.card) :
    (event T ((A ∪ B) \ T)).card = (event A B).card := by
  let U := A ∪ B
  let W := U \ T
  have hTW : Disjoint T W := Finset.disjoint_left.2 (fun _ ht hw => (Finset.mem_sdiff.1 hw).2 ht)
  have hU : T ∪ W = U := by
    rw [Finset.union_comm]
    exact Finset.sdiff_union_of_subset hT
  have hw : B.card = W.card := by
    dsimp [W, U]
    rw [Finset.card_sdiff_of_subset hT, Finset.card_union_of_disjoint hAB, hc]
    omega
  let eA : A ≃ T := Finset.equivOfCardEq hc.symm
  let eB : B ≃ W := Finset.equivOfCardEq hw
  let src := splitUnion A B hAB
  let dst : U ≃ T ⊕ W := (Equiv.subtypeEquivRight (fun x => by rw [hU])).symm.trans
    (splitUnion T W hTW)
  let η : Equiv.Perm U := src.trans ((eA.sumCongr eB).trans dst.symm)
  let emb : U ↪ Fin N := ⟨Subtype.val, Subtype.val_injective⟩
  let γ := η.viaEmbedding emb
  have hA (a : A) : γ a.val = (eA a).val := by
    have h1 := Equiv.Perm.viaEmbedding_apply η emb (src.symm (Sum.inl a))
    change γ ((src.symm (Sum.inl a)).val) = (η (src.symm (Sum.inl a))).val at h1
    rw [splitUnion_left hAB] at h1
    simp only [η, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply, Sum.map_inl] at h1
    exact h1.trans (splitUnion_left hTW (eA a))
  have hB (b : B) : γ b.val = (eB b).val := by
    have h1 := Equiv.Perm.viaEmbedding_apply η emb (src.symm (Sum.inr b))
    change γ ((src.symm (Sum.inr b)).val) = (η (src.symm (Sum.inr b))).val at h1
    rw [splitUnion_right hAB] at h1
    simp only [η, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply, Sum.map_inr] at h1
    exact h1.trans (splitUnion_right hTW (eB b))
  refine Finset.card_bij' (fun π _ => γ.trans π) (fun π _ => γ.symm.trans π) ?_ ?_ ?_ ?_
  · intro π hπ
    apply mem_event.2
    intro a ha b hb
    change π (γ a) < π (γ b)
    rw [hA ⟨a,ha⟩, hB ⟨b,hb⟩]
    exact mem_event.1 hπ _ (eA ⟨a,ha⟩).2 _ (eB ⟨b,hb⟩).2
  · intro π hπ
    apply mem_event.2
    intro a ha b hb
    let a' := eA.symm ⟨a,ha⟩
    let b' := eB.symm ⟨b,hb⟩
    have ha' : γ a'.val = a := by simpa [a'] using hA a'
    have hb' : γ b'.val = b := by simpa [b'] using hB b'
    change π (γ.symm a) < π (γ.symm b)
    rw [← ha', ← hb', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact mem_event.1 hπ _ a'.2 _ b'.2
  · intro π _
    exact Equiv.ext (fun x => by simp)
  · intro π _
    exact Equiv.ext (fun x => by simp)

private theorem event_probability {N : ℕ} (A B : Finset (Fin N)) (h : Disjoint A B) :
    (1 : ℝ) / (((A.card + B.card).choose A.card : ℕ) : ℝ) ≤
      ((event A B).card : ℝ) / (N.factorial : ℝ) := by
  let U := A ∪ B
  let I := U.powersetCard A.card
  let E (T : Finset (Fin N)) := event T (U \ T)
  have hU : U.card = A.card + B.card := Finset.card_union_of_disjoint h
  have hfull : I.biUnion E = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro π
    obtain ⟨T,hT,hπ⟩ := initial_subset U A.card (by rw [hU]; omega) π
    exact Finset.mem_biUnion.2 ⟨T,hT,mem_event.2 hπ⟩
  have hcount : N.factorial ≤ ((A.card + B.card).choose A.card) * (event A B).card := by
    calc
      N.factorial = (I.biUnion E).card := by rw [hfull]; simp [Fintype.card_perm]
      _ ≤ ∑ T ∈ I, (E T).card := Finset.card_biUnion_le
      _ = I.card * (event A B).card := by
        apply Finset.sum_const_nat
        intro T hT
        exact events_equal A B T h (Finset.mem_powersetCard.1 hT).1 (Finset.mem_powersetCard.1 hT).2
      _ = _ := by simp [I, hU, Finset.card_powersetCard]
  have hp : 0 < ((A.card+B.card).choose A.card : ℝ) := by
    exact_mod_cast (Nat.choose_pos (by omega : A.card ≤ A.card+B.card))
  have hfac : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  apply (div_le_div_iff₀ hp hfac).2
  rw [one_mul, mul_comm]
  exact_mod_cast hcount

private theorem bollobas (N m : ℕ) (A B : Fin m → Finset (Fin N))
    (hd : ∀ i, Disjoint (A i) (B i)) (hc : ∀ i j, i ≠ j → ((A i) ∩ (B j)).Nonempty) :
    (∑ i : Fin m, (1 : ℝ) / ((A i).card + (B i).card).choose (A i).card) ≤ 1 := by
  let E (i : Fin m) := event (A i) (B i)
  have hpair : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint E := by
    intro i _ j _ hij
    apply Finset.disjoint_left.2
    intro π hπi hπj
    obtain ⟨x,hx⟩ := hc i j hij
    obtain ⟨y,hy⟩ := hc j i hij.symm
    have hx' := Finset.mem_inter.1 hx
    have hy' := Finset.mem_inter.1 hy
    exact lt_asymm (mem_event.1 hπi x hx'.1 y hy'.2) (mem_event.1 hπj y hy'.1 x hx'.2)
  have hsum : (∑ i, (E i).card) ≤ N.factorial := by
    calc
      _ = (Finset.univ.biUnion E).card := (Finset.card_biUnion hpair).symm
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin N))).card := Finset.card_le_card (Finset.subset_univ _)
      _ = _ := by simp [Fintype.card_perm]
  have hfac : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  calc
    _ ≤ ∑ i, ((E i).card : ℝ) / (N.factorial : ℝ) :=
      Finset.sum_le_sum (fun i _ => event_probability (A i) (B i) (hd i))
    _ = (∑ i, ((E i).card : ℝ)) / (N.factorial : ℝ) := by simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ 1 := (div_le_one hfac).2 (by rw [← Nat.cast_sum]; exact_mod_cast hsum)

private def pair (i : Fin 6) : Finset (Fin 4) :=
  match i.val with
  | 0 => {0,1}
  | 1 => {0,2}
  | 2 => {0,3}
  | 3 => {1,2}
  | 4 => {1,3}
  | _ => {2,3}

private def comp (i : Fin 6) : Finset (Fin 4) := Finset.univ \ pair i

theorem coefficient_floor {C : ℝ} (h : BollobasUniform22MaxPairsBound C) : 6 ≤ C := by
  have hc := h 4 6 pair comp (by decide +kernel) (by decide +kernel)
  exact hc

theorem target_bound : BollobasUniform22MaxPairsBound 6 := by
  intro N m A B h hc
  have hprob := bollobas N m A B (fun i => (h i).2.2) hc
  simp_rw [(fun i => (h i).1), (fun i => (h i).2.1)] at hprob
  have h6 : Nat.choose (2+2) 2 = 6 := rfl
  simp only [h6] at hprob
  norm_num at hprob
  linarith

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
