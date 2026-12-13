import PNeqNpCircuitDag.Specs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Prod

open scoped Classical

namespace PNeqNpCircuitDag.SubQuadraticInputSupportCircuitEliminator

open PNeqNpCircuitDag.Specs

private def GateRelations {N S : ℕ} (op : Fin S → Fin 3)
    (left right : Fin S → Fin (N + S)) (wire : Fin (N + S) → Bool) : Prop :=
  ∀ (g : Fin S) (w : Fin (N + S)), w.val = N + g.val →
    wire w = if (op g).val = 0 then (wire (left g) && wire (right g))
      else if (op g).val = 1 then (wire (left g) || wire (right g))
      else !(wire (left g))

private theorem inputSupport {N S : ℕ} (op : Fin S → Fin 3)
    (left right : Fin S → Fin (N + S))
    (htop : ∀ g, (left g).val < N + g.val ∧ (right g).val < N + g.val)
    (t : ℕ) (ht : t ≤ S) (W : Finset (Fin (N + S))) (hW : ∀ w ∈ W, w.val < N + t) :
    ∃ P : Finset (Fin (N + S)), P.card ≤ W.card + t ∧ (∀ i ∈ P, i.val < N) ∧
      ∀ a b, GateRelations op left right a → GateRelations op left right b →
        (∀ i ∈ P, a i = b i) → ∀ i ∈ W, a i = b i := by
  induction t generalizing W with
  | zero =>
    exact ⟨W, by simp, by simpa using hW, fun _ _ _ _ h => h⟩
  | succ t ih =>
    let g : Fin S := ⟨t, by omega⟩
    let top : Fin (N + S) := ⟨N + t, by omega⟩
    by_cases hm : top ∈ W
    · let V := insert (left g) (insert (right g) (W.erase top))
      have hV : ∀ i ∈ V, i.val < N + t := by
        intro i hi
        simp only [V, Finset.mem_insert, Finset.mem_erase] at hi
        rcases hi with rfl | rfl | ⟨hne, hi⟩
        · exact (htop g).1
        · exact (htop g).2
        · have hx := hW i hi
          have he : i.val ≠ N + t := fun he => hne (Fin.ext he)
          omega
      have hc : V.card ≤ W.card + 1 := by
        have h₁ := Finset.card_insert_le (left g) (insert (right g) (W.erase top))
        have h₂ := Finset.card_insert_le (right g) (W.erase top)
        have ha := Finset.card_erase_add_one hm
        change V.card ≤ _ at h₁
        omega
      obtain ⟨P, hP, hbase, hagree⟩ := ih (by omega) V hV
      refine ⟨P, by omega, hbase, ?_⟩
      intro a b ha hb he w hw
      have hVAgree := hagree a b ha hb he
      by_cases hwt : w = top
      · subst w
        rw [ha g top rfl, hb g top rfl, hVAgree _ (by simp [V]), hVAgree _ (by simp [V])]
      · exact hVAgree w (by simp [V, hwt, hw])
    · have hW' : ∀ w ∈ W, w.val < N + t := by
        intro w hw
        have hx := hW w hw
        have he : w.val ≠ N + t := fun he => hm ((Fin.ext he : w = top) ▸ hw)
        omega
      obtain ⟨P, hP, hbase, hagree⟩ := ih (by omega) W hW'
      exact ⟨P, by omega, hbase, hagree⟩

private def wireAt {n S : ℕ} (p : Fin n × Fin n) : Fin (n * n + S) :=
  Fin.castLE (Nat.le_add_right _ _) (finProdFinEquiv p)

private theorem wireAt_val {n S : ℕ} (p : Fin n × Fin n) :
    (wireAt p : Fin (n * n + S)).val = p.1.val * n + p.2.val := by
  change p.2.val + n * p.1.val = _
  ac_rfl

private theorem wireAt_injective (n S : ℕ) :
    Function.Injective (wireAt : Fin n × Fin n → Fin (n * n + S)) := by
  intro p q h
  apply finProdFinEquiv.injective
  exact Fin.ext (congrArg (fun i : Fin (n * n + S) => i.val) h)

private theorem unreadEdge {n S : ℕ} (P : Finset (Fin (n * n + S))) (hP : P.card < n.choose 2) :
    ∃ p : Fin n × Fin n, p.1 < p.2 ∧ wireAt p ∉ P ∧ wireAt p.swap ∉ P := by
  let V : Finset (Fin n) := Finset.univ
  let E := (V ×ˢ V).filter (fun p => p.1 < p.2)
  have hE : E.card = n.choose 2 := by
    change ((V ×ˢ V).filter (fun p => p.1 < p.2)).card = _
    rw [Finset.card_product_filter_lt]
    simp [V]
  by_contra h
  let f (p : Fin n × Fin n) : Fin (n * n + S) :=
    if wireAt p ∈ P then wireAt p else wireAt p.swap
  have hm : Set.MapsTo f (E : Set (Fin n × Fin n)) P := by
    intro p hp
    have hp' := (Finset.mem_filter.mp (show p ∈ E from hp)).2
    change f p ∈ P
    by_cases he : wireAt p ∈ P
    · simp [f, he]
    · have he' : wireAt p.swap ∈ P := by
        by_contra hn
        exact h ⟨p, hp', he, hn⟩
      simpa [f, he] using he'
  have hi : (E : Set (Fin n × Fin n)).InjOn f := by
    intro p hp q hq hf
    have hp' := (Finset.mem_filter.mp (show p ∈ E from hp)).2
    have hq' := (Finset.mem_filter.mp (show q ∈ E from hq)).2
    by_cases hp₀ : wireAt p ∈ P <;> by_cases hq₀ : wireAt q ∈ P <;>
      simp only [f, hp₀, hq₀, ite_true, ite_false] at hf
    · exact wireAt_injective n S hf
    · have he := wireAt_injective n S hf
      rw [he] at hp'
      exact (lt_asymm hp' hq').elim
    · have he := wireAt_injective n S hf
      rw [← he] at hq'
      exact (lt_asymm hp' hq').elim
    · simpa only [Prod.swap_swap] using congrArg Prod.swap (wireAt_injective n S hf)
  exact (not_le_of_gt hP) (hE ▸ Finset.card_le_card_of_injOn f hm hi)

private theorem edgeSwap {n : ℕ} (u v : Fin n) (p : Fin n × Fin n) :
    ((u, v) = p ∨ (u, v) = p.swap) ↔ ((v, u) = p ∨ (v, u) = p.swap) := by
  constructor <;> rintro (h | h)
  · exact Or.inr (congrArg Prod.swap h)
  · exact Or.inl (by simpa using congrArg Prod.swap h)
  · exact Or.inr (congrArg Prod.swap h)
  · exact Or.inl (by simpa using congrArg Prod.swap h)

theorem subquad_input_support_circ_ok : PNeqNpCircuitDag.Specs.SubQuadraticInputSupportCircuitEliminatorSpec := by
  intro n S op left right out hn hsmall htop hcompute
  obtain ⟨P, hP, hbase, hagree⟩ := inputSupport op left right htop S le_rfl {out}
    (by intro w hw; exact w.isLt)
  have hPc : P.card ≤ S + 1 := by simpa [Nat.add_comm] using hP
  obtain ⟨p, hp, hmiss, hmiss'⟩ := unreadEdge P (hPc.trans_lt (by
    have he : (n * (n - 1)) % 2 = 0 := by
      rw [Nat.mul_mod n (n - 1)]
      rcases (show n % 2 = 0 ∨ (n - 1) % 2 = 0 by omega) with he | he <;> simp [he]
    rw [Nat.choose_two_right]
    omega))
  have hpair : ({p.1, p.2} : Finset (Fin n)).card ≤ n / 2 := by
    have h := Finset.card_insert_le p.1 ({p.2} : Finset (Fin n))
    simp only [Finset.card_singleton] at h
    omega
  obtain ⟨K, hpK, _, hK⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ ({p.1, p.2} : Finset (Fin n))) hpair
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  let adj (u v : Fin n) : Bool := decide (u ∈ K ∧ v ∈ K ∧ u ≠ v)
  let cut (u v : Fin n) : Bool := adj u v && !(decide ((u, v) = p ∨ (u, v) = p.swap))
  have hd : ∀ u, adj u u = false := by simp [adj]
  have hs : ∀ u v, adj u v = adj v u := by
    intro u v
    have he : (u ∈ K ∧ v ∈ K ∧ u ≠ v) = (v ∈ K ∧ u ∈ K ∧ v ≠ u) :=
      propext ⟨fun ⟨hu, hv, hne⟩ => ⟨hv, hu, hne.symm⟩,
        fun ⟨hv, hu, hne⟩ => ⟨hu, hv, hne.symm⟩⟩
    simp only [adj, he]
  have hd' : ∀ u, cut u u = false := by intro u; simp [cut, hd]
  have hs' : ∀ u v, cut u v = cut v u := by
    intro u v
    have he : ((u, v) = p ∨ (u, v) = p.swap) = ((v, u) = p ∨ (v, u) = p.swap) :=
      propext (edgeSwap u v p)
    simp only [cut, hs u v, he]
  obtain ⟨w, hwIn, hwGate, hwOut⟩ := hcompute adj hd hs
  obtain ⟨v, hvIn, hvGate, hvOut⟩ := hcompute cut hd' hs'
  have hin : ∀ i ∈ P, w i = v i := by
    intro i hi
    let j : Fin (n * n) := ⟨i.val, hbase i hi⟩
    let q := (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)).symm j
    have he : (wireAt q : Fin (n * n + S)) = i := by
      apply Fin.ext
      change (finProdFinEquiv q).val = i.val
      rw [Equiv.apply_symm_apply]
    have hq : q ≠ p := by
      intro h
      exact hmiss (by simpa only [← h, he] using hi)
    have hq' : q ≠ p.swap := by
      intro h
      exact hmiss' (by simpa only [← h, he] using hi)
    have hval : i.val = q.1.val * n + q.2.val := he ▸ wireAt_val q
    rw [hwIn q.1 q.2 i hval, hvIn q.1 q.2 i hval]
    change adj q.1 q.2 = (adj q.1 q.2 && !(decide (q = p ∨ q = p.swap)))
    simp [hq, hq']
  have hout := hagree w v hwGate hvGate hin out (Finset.mem_singleton_self _)
  have hcl : w out = true := hwOut.mpr ⟨K, hK.ge, by
    intro u hu q hq hne
    simp [adj, hu, hq, hne]⟩
  obtain ⟨L, hL, hcut⟩ := hvOut.mp (hout ▸ hcl)
  have hLK : L ⊆ K := by
    intro u hu
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < L.card by omega)
    obtain ⟨z, hz, huz⟩ : ∃ z ∈ L, u ≠ z := by
      by_cases he : u = a
      · exact ⟨b, hb, he.trans_ne hab⟩
      · exact ⟨a, ha, he⟩
    have hc : adj u z = true := (Bool.and_eq_true_iff.mp (hcut u hu z hz huz)).1
    exact (of_decide_eq_true hc).1
  have heq := Finset.eq_of_subset_of_card_le hLK (hK ▸ hL)
  have hp₁ : p.1 ∈ L := heq ▸ hpK (by simp)
  have hp₂ : p.2 ∈ L := heq ▸ hpK (by simp)
  have hf := hcut p.1 hp₁ p.2 hp₂ hp.ne
  simp [cut] at hf

end PNeqNpCircuitDag.SubQuadraticInputSupportCircuitEliminator
