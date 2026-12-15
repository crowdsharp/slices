import ErdosKoRadoDag.Specs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Set

namespace ErdosKoRadoDag.FixedKSetCyclicPermCountWitness

private theorem preserving_count {α : Type} [Fintype α]
    (A B : Finset α) (hcard : A.card = B.card) (E : Finset (Equiv.Perm α))
    (hE : ∀ p : Equiv.Perm α, p ∈ E ↔ ∀ x, x ∈ A ↔ p x ∈ B) :
    E.card = A.card.factorial * (Fintype.card α - A.card).factorial := by
  classical
  let a : Set α := A
  let b : Set α := B
  let P := {p : Equiv.Perm α // ∀ x, x ∈ a ↔ p x ∈ b}
  let Q := (a ≃ b) × ((aᶜ : Set α) ≃ (bᶜ : Set α))
  let join (q : Q) : Equiv.Perm α :=
    (Equiv.Set.sumCompl a).symm.trans ((Equiv.sumCongr q.1 q.2).trans (Equiv.Set.sumCompl b))
  have join_mem (q : Q) (x : α) : x ∈ a ↔ join q x ∈ b := by
    by_cases hx : x ∈ a
    · refine iff_of_true hx ?_
      change ((Equiv.Set.sumCompl a).symm.trans
        ((Equiv.sumCongr q.1 q.2).trans (Equiv.Set.sumCompl b))) x ∈ b
      rw [Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hx]
      exact (q.1 ⟨x, hx⟩).property
    · refine iff_of_false hx ?_
      change ¬ ((Equiv.Set.sumCompl a).symm.trans
        ((Equiv.sumCongr q.1 q.2).trans (Equiv.Set.sumCompl b))) x ∈ b
      rw [Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hx]
      exact (q.2 ⟨x, hx⟩).property
  let restrict (p : P) : Q :=
    (p.val.subtypeEquiv p.property,
     p.val.subtypeEquiv (fun x => not_congr (p.property x)))
  let split : P ≃ Q :=
    { toFun := restrict
      invFun := fun q => ⟨join q, join_mem q⟩
      left_inv := by
        intro p
        apply Subtype.ext
        ext x
        by_cases hx : x ∈ a
        · change join (restrict p) x = p.val x
          simp only [join, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hx]
          rfl
        · change join (restrict p) x = p.val x
          simp only [join, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hx]
          rfl
      right_inv := by
        intro q
        apply Prod.ext
        · ext x
          change join q x.val = q.1 x
          simp only [join, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply x]
          rfl
        · ext x
          change join q x.val = q.2 x
          simp only [join, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_compl x]
          rfl }
  have ha : Fintype.card a = A.card := Fintype.card_coe A
  have hb : Fintype.card b = B.card := Fintype.card_coe B
  have h₁ : Fintype.card a = Fintype.card b := ha.trans (hcard.trans hb.symm)
  have h₂ : Fintype.card (↥(aᶜ : Set α)) = Fintype.card (↥(bᶜ : Set α)) := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, h₁]
  have hfilter : Fintype.card P = E.card := Fintype.card_of_subtype E hE
  let : Fintype Q := by
    dsimp only [Q]
    infer_instance
  rw [← hfilter, Fintype.card_congr split]
  change Fintype.card ((a ≃ b) × ((aᶜ : Set α) ≃ (bᶜ : Set α))) = _
  rw [Fintype.card_prod, Fintype.card_equiv (Fintype.equivOfCardEq h₁),
    Fintype.card_equiv (Fintype.equivOfCardEq h₂), Fintype.card_compl_set, ha]

private def window {n : ℕ} (k : ℕ) (s : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => (x - s).val < k

private theorem window_card {n k : ℕ} [NeZero n] (hkn : k ≤ n) (s : Fin n) :
    (window k s).card = k := by
  let emb : Fin k ↪ Fin n := (Fin.castLEEmb hkn).trans (Equiv.addRight s).toEmbedding
  have heq : (Finset.univ.map emb) = window k s := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, window, Finset.mem_filter]
    constructor
    · rintro ⟨y, rfl⟩
      change (((y.castLE hkn) + s) - s).val < k
      rw [add_sub_cancel_right]
      exact y.isLt
    · intro hx
      refine ⟨⟨(x - s).val, hx⟩, ?_⟩
      exact sub_add_cancel x s
  rw [← heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem window_injective {n k : ℕ} [NeZero n] (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    Function.Injective (window (n := n) k) := by
  have self_mem (s : Fin n) : s ∈ window k s := by
    simp [window, show 0 < k by omega]
  have impossible (s t : Fin n) (hst : s < t) (heq : window k s = window k t) : False := by
    have hs : s ∈ window k t := heq ▸ self_mem s
    have ht : t ∈ window k s := heq.symm ▸ self_mem t
    have hs' := (Finset.mem_filter.mp hs).2
    have ht' := (Finset.mem_filter.mp ht).2
    rw [Fin.coe_sub_iff_lt.mpr hst] at hs'
    rw [Fin.coe_sub_iff_le.mpr hst.le] at ht'
    have hl : s.val < t.val := hst
    have hb := t.isLt
    omega
  intro s t heq
  rcases lt_trichotomy s t with h | h | h
  · exact (impossible s t h heq).elim
  · exact h
  · exact (impossible t s h heq.symm).elim

theorem fixed_kset_perm_cnt_ok : Specs.FixedKSetCyclicPermCountWitnessSpec := by
  classical
  intro n k A hk hn hA
  let : NeZero n := ⟨by omega⟩
  let E (s : Fin n) := Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
    ∀ x, x ∈ A ↔ p x ∈ window k s)
  have hpair : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint E := by
    intro s _ t _ hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hs := (Finset.mem_filter.mp hp).2
    have ht := (Finset.mem_filter.mp hq).2
    apply hne (window_injective hk hn _)
    ext y
    simpa only [Equiv.apply_symm_apply] using (hs (p.symm y)).symm.trans (ht (p.symm y))
  have hval (x s : Fin n) : (x - s).val = (x.val + n - s.val) % n := by
    rw [Fin.val_sub]
    congr 1
    have hs := s.isLt
    omega
  have heq (p : Equiv.Perm (Fin n)) (s : Fin n) :
      (Finset.univ.filter (fun x : Fin n => ((p x).val + n - s.val) % n < k) = A) ↔
        (∀ x, x ∈ A ↔ p x ∈ window k s) := by
    rw [Finset.ext_iff]
    apply forall_congr'
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, window, hval]
    exact iff_comm
  have hunion : (Finset.univ.biUnion E) = Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
      ∃ s : Fin n, Finset.univ.filter (fun x : Fin n => ((p x).val + n - s.val) % n < k) = A) := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, E, heq]
  have hc (s : Fin n) : (E s).card = k.factorial * (n - k).factorial := by
    have hwin := window_card (show k ≤ n by omega) s
    rw [preserving_count A (window k s) (hA.trans hwin.symm) (E s) (by simp [E]),
      hA, Fintype.card_fin]
  rw [Nat.mul_one, ← hunion]
  rw [Finset.card_biUnion hpair]
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  exact (Nat.mul_assoc _ _ _).symm

#print axioms fixed_kset_perm_cnt_ok
end ErdosKoRadoDag.FixedKSetCyclicPermCountWitness
