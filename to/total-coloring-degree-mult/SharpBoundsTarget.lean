/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.TotalColoringDegreeMultBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : TotalColoringDegreeMultBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/to/total-coloring-degree-mult/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Behzad–Vizing Total Chromatic Degree Multiplier (chi''(G) <= C * Delta + 2) (`total-coloring-degree-mult`):
    Universal degree multiplier C such that every simple graph of max degree <= Delta (Delta >= 1) admits a proper total K-coloring with K <= C * Delta + 2. -/
def TotalColoringDegreeMultBound (C : ℝ) : Prop :=
  ∀ (n Δ : ℕ) (adj : Fin n → Fin n → Bool),
    1 ≤ Δ →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card ≤ Δ) →
    ∃ (K : ℕ) (cv : Fin n → Fin K) (ce : Fin n → Fin n → Fin K),
      (K : ℝ) ≤ C * (Δ : ℝ) + 2 ∧
      (∀ u v : Fin n, ce u v = ce v u) ∧
      (∀ u v : Fin n, adj u v = true → cv u ≠ cv v ∧ cv u ≠ ce u v ∧ cv v ≠ ce u v) ∧
      (∀ u v w : Fin n, v ≠ w → adj u v = true → adj u w = true → ce u v ≠ ce u w)

private theorem greedy {V : Type} [Fintype V] (R : V → V → Prop) (K : ℕ)
    (hK : 0 < K) (hsym : (∀ ⦃x y⦄, R x y → R y x)) (hirr : (∀ x, ¬ R x x))
    (hdeg : ∀ x, (Finset.univ.filter (R x)).card < K) :
    ∃ c : V → Fin K, ∀ x y, R x y → c x ≠ c y := by
  have hc (S : Finset V) :
      ∃ c : V → Fin K, ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0,hK⟩, by simp⟩
    | @insert x S hx ih =>
      obtain ⟨c,hc⟩ := ih
      let used := (S.filter (R x)).image c
      have hused : used.card < K :=
        Finset.card_image_le.trans_lt ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans_lt (hdeg x))
      have hex : ∃ z : Fin K, z ∉ used := by
        by_contra! hh
        have eq : (Finset.univ : Finset (Fin K)) = used := Finset.eq_univ_of_forall hh |>.symm
        have h := congrArg Finset.card eq
        rw [Finset.card_univ,Fintype.card_fin] at h
        omega
      obtain ⟨z,hz⟩ := hex
      refine ⟨Function.update c x z, ?_⟩
      intro u hu v hv huv
      by_cases huX : u = x
      · subst u
        by_cases hvX : v = x
        · subst v
          exact (hirr _ huv).elim
        · have hvS := (Finset.mem_insert.mp hv).resolve_left hvX
          rw [Function.update_self, Function.update_of_ne hvX]
          exact fun h => hz (h ▸ Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hvS,huv⟩))
      · have huS := (Finset.mem_insert.mp hu).resolve_left huX
        by_cases hvX : v = x
        · subst v
          rw [Function.update_of_ne huX, Function.update_self]
          exact fun h => hz (h ▸ Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨huS,hsym huv⟩))
        · have hvS := (Finset.mem_insert.mp hv).resolve_left hvX
          simpa only [Function.update_of_ne huX,Function.update_of_ne hvX] using hc u huS v hvS huv
  obtain ⟨c,hc⟩ := hc Finset.univ
  exact ⟨c, fun x y h => hc x (Finset.mem_univ _) y (Finset.mem_univ _) h⟩

private abbrev Edge {n : ℕ} (adj : Fin n → Fin n → Bool) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ adj e.1 e.2 = true}

private abbrev Entity {n : ℕ} (adj : Fin n → Fin n → Bool) := Fin n ⊕ Edge adj

private def incident {n : ℕ} {a : Fin n → Fin n → Bool} (v : Fin n) (e : Edge a) : Prop :=
  e.val.1 = v ∨ e.val.2 = v

private def conflict {n : ℕ} (a : Fin n → Fin n → Bool) : Entity a → Entity a → Prop
  | .inl u, .inl v => a u v = true
  | .inl u, .inr e => incident u e
  | .inr e, .inl u => incident u e
  | .inr e, .inr f => e ≠ f ∧ (incident e.val.1 f ∨ incident e.val.2 f)

private theorem conflict_symm {n : ℕ} {a : Fin n → Fin n → Bool}
    (hs : ∀ u v, a u v = a v u) : ∀ ⦃x y⦄, conflict a x y → conflict a y x := by
  rintro (u|e) (v|f) h
  · exact (hs v u).trans h
  · exact h
  · exact h
  · rcases h with ⟨hne,(h|h)⟩
    · rcases h with h|h
      · exact ⟨Ne.symm hne, Or.inl (Or.inl h.symm)⟩
      · exact ⟨Ne.symm hne, Or.inr (Or.inl h.symm)⟩
    · rcases h with h|h
      · exact ⟨Ne.symm hne, Or.inl (Or.inr h.symm)⟩
      · exact ⟨Ne.symm hne, Or.inr (Or.inr h.symm)⟩

private theorem conflict_irrefl {n : ℕ} {a : Fin n → Fin n → Bool}
    (hl : ∀ v, a v v = false) : ∀ x, ¬ conflict a x x := by
  rintro (v|e)
  · simp [conflict,hl]
  · simp [conflict]

private noncomputable def incidentEdges {n : ℕ} (a : Fin n → Fin n → Bool) (u : Fin n) :
    Finset (Edge a) := Finset.univ.filter (incident u)

private theorem incident_card {n Δ : ℕ} {a : Fin n → Fin n → Bool}
    (hs : ∀ u v, a u v = a v u)
    (hd : ∀ u, (Finset.univ.filter (fun v => a u v = true)).card ≤ Δ) (u : Fin n) :
    (incidentEdges a u).card ≤ Δ := by
  let f (e : Edge a) := if e.val.1 = u then e.val.2 else e.val.1
  apply (Finset.card_le_card_of_injOn f ?_ ?_).trans (hd u)
  · intro e he
    have h : incident u e := (Finset.mem_filter.mp he).2
    apply Finset.mem_filter.2
    refine ⟨Finset.mem_univ _,?_⟩
    rcases h with h | h
    · simpa [f,h] using e.property.2
    · have hn : e.val.1 ≠ u := fun hx => e.property.1.ne (hx.trans h.symm)
      simpa [f,hn,h,hs u e.val.1] using e.property.2
  · intro e he g hg h
    have he' : incident u e := (Finset.mem_filter.mp he).2
    have hg' : incident u g := (Finset.mem_filter.mp hg).2
    obtain ⟨⟨i,j⟩,hi⟩ := e
    obtain ⟨⟨k,l⟩,hk⟩ := g
    rcases hi with ⟨hij,hja⟩
    rcases hk with ⟨hkl,hka⟩
    change i = u ∨ j = u at he'
    change k = u ∨ l = u at hg'
    rcases he' with rfl|rfl <;> rcases hg' with hgu|hgu
    · subst k
      have he : j = l := by simpa [f] using h
      exact Subtype.ext (Prod.ext rfl he)
    · subst l
      have he : j = k := by simpa [f,hkl.ne] using h
      subst k
      exact (lt_asymm hij hkl).elim
    · subst k
      have he : i = l := by simpa [f,hij.ne] using h
      subst l
      exact (lt_asymm hij hkl).elim
    · subst l
      have he : i = k := by simpa [f,hij.ne,hkl.ne] using h
      exact Subtype.ext (Prod.ext he rfl)

private theorem conflict_card {n Δ : ℕ} {a : Fin n → Fin n → Bool}
    (hs : ∀ u v, a u v = a v u)
    (hd : ∀ u, (Finset.univ.filter (fun v => a u v = true)).card ≤ Δ) (x : Entity a) :
    (Finset.univ.filter (conflict a x)).card ≤ 2*Δ := by
  cases x with
  | inl u =>
    let V := (Finset.univ.filter (fun v => a u v = true)).image
      (Sum.inl : Fin n → Entity a)
    let E := (incidentEdges a u).image (Sum.inr : Edge a → Entity a)
    have h : (Finset.univ.filter (conflict a (Sum.inl u))) ⊆ V ∪ E := by
      intro z hz
      have hz' := (Finset.mem_filter.mp hz).2
      cases z with
      | inl v => exact Finset.mem_union_left _ <| Finset.mem_image_of_mem _ <|
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz'⟩
      | inr e => exact Finset.mem_union_right _ <| Finset.mem_image_of_mem _ <|
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz'⟩
    have hV : V.card ≤ Δ := Finset.card_image_le.trans (hd u)
    have hE : E.card ≤ Δ := Finset.card_image_le.trans (incident_card hs hd u)
    exact ((Finset.card_le_card h).trans (Finset.card_union_le _ _)).trans (by omega)
  | inr e =>
    let V : Finset (Entity a) := {Sum.inl e.val.1, Sum.inl e.val.2}
    let I (u : Fin n) := ((incidentEdges a u).erase e).image (Sum.inr : Edge a → Entity a)
    have h : (Finset.univ.filter (conflict a (Sum.inr e))) ⊆ V ∪ (I e.val.1 ∪ I e.val.2) := by
      intro z hz
      have hz' := (Finset.mem_filter.mp hz).2
      cases z with
      | inl v =>
        change e.val.1 = v ∨ e.val.2 = v at hz'
        rcases hz' with rfl|rfl <;> simp [V]
      | inr f =>
        change e ≠ f ∧ (incident e.val.1 f ∨ incident e.val.2 f) at hz'
        have hi (u : Fin n) (hu : incident u f) : Sum.inr f ∈ I u :=
          Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
            ⟨Ne.symm hz'.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩)
        exact Finset.mem_union_right _ (hz'.2.elim
          (fun hu => Finset.mem_union_left _ (hi _ hu))
          (fun hu => Finset.mem_union_right _ (hi _ hu)))
    have hV : V.card ≤ 2 := Finset.card_le_two
    have hI (u : Fin n) (hu : incident u e) : (I u).card+1 ≤ Δ := by
      have he : e ∈ incidentEdges a u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
      have h1 : (I u).card ≤ ((incidentEdges a u).erase e).card := Finset.card_image_le
      have h2 := Finset.card_erase_add_one he
      have h3 := incident_card hs hd u
      omega
    have h₁ := hI e.val.1 (Or.inl rfl)
    have h₂ := hI e.val.2 (Or.inr rfl)
    have hU : (I e.val.1 ∪ I e.val.2).card ≤ (I e.val.1).card + (I e.val.2).card := Finset.card_union_le _ _
    exact ((Finset.card_le_card h).trans (Finset.card_union_le _ _)).trans (by omega)

private noncomputable def edgeOf {n : ℕ} {a : Fin n → Fin n → Bool}
    (hs : ∀ u v, a u v = a v u) (hl : ∀ u, a u u = false)
    (u v : Fin n) (h : a u v = true) : Edge a :=
  if huv : u < v then ⟨(u,v),huv,h⟩ else
    ⟨(v,u),lt_of_le_of_ne (le_of_not_gt huv) (fun he => by change v = u at he; subst v; simp [hl] at h),
      (hs v u).trans h⟩

private theorem edge_ends {n : ℕ} {a : Fin n → Fin n → Bool}
    (hs : ∀ u v, a u v = a v u) (hl : ∀ u, a u u = false)
    (u v : Fin n) (h : a u v = true) :
    let e := edgeOf hs hl u v h
    ((e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u)) := by
  dsimp [edgeOf]
  split <;> simp

theorem target_bound : TotalColoringDegreeMultBound 2 := by
  intro n Δ a hΔ hl hs hd
  obtain ⟨c,hc⟩ := greedy (conflict a) (2*Δ+1) (by omega) (conflict_symm hs)
    (conflict_irrefl hl) (fun x => Nat.lt_succ_of_le (conflict_card hs hd x))
  let cv (u : Fin n) := c (Sum.inl u)
  let ce (u v : Fin n) : Fin (2*Δ+1) :=
    if h : a u v = true then c (Sum.inr (edgeOf hs hl u v h)) else 0
  have ce_apply (u v : Fin n) (h : a u v = true) : ce u v = c (Sum.inr (edgeOf hs hl u v h)) := by
    simp [ce,h]
  have ce_symm (u v : Fin n) : ce u v = ce v u := by
    by_cases h : a u v = true
    · have h' : a v u = true := (hs v u).trans h
      have hne : u ≠ v := fun he => by subst v; simp [hl] at h
      rw [ce_apply u v h, ce_apply v u h']
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · simp [edgeOf,hlt,hlt.not_gt]
      · simp [edgeOf,hlt,hlt.not_gt]
    · have h' : ¬ a v u = true := fun h' => h ((hs u v).trans h')
      simp [ce,h,h']
  refine ⟨2*Δ+1,cv,ce,by push_cast; linarith,ce_symm,?_,?_⟩
  · intro u v h
    rw [ce_apply u v h]
    refine ⟨hc _ _ h, hc _ _ ?_, hc _ _ ?_⟩
    · rcases edge_ends hs hl u v h with h' | h'
      · exact Or.inl h'.1
      · exact Or.inr h'.2
    · rcases edge_ends hs hl u v h with h' | h'
      · exact Or.inr h'.2
      · exact Or.inl h'.1
  · intro u v w hne hv hw
    rw [ce_apply u v hv,ce_apply u w hw]
    apply hc
    let e := edgeOf hs hl u v hv
    let f := edgeOf hs hl u w hw
    change e ≠ f ∧ (incident e.val.1 f ∨ incident e.val.2 f)
    have huv : u ≠ v := fun he => by subst v; simp [hl] at hv
    have huw : u ≠ w := fun he => by subst w; simp [hl] at hw
    have he : (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u) := edge_ends hs hl u v hv
    have hf : (f.val.1 = u ∧ f.val.2 = w) ∨ (f.val.1 = w ∧ f.val.2 = u) := edge_ends hs hl u w hw
    constructor
    · intro h
      rw [h] at he
      rcases he with he|he <;> rcases hf with hf|hf
      · exact hne (he.2.symm.trans hf.2)
      · exact huw (he.1.symm.trans hf.1)
      · exact huv (hf.1.symm.trans he.1)
      · exact hne (he.1.symm.trans hf.1)
    · have hf' : incident u f := hf.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
      exact he.elim (fun h => Or.inl (h.1.symm ▸ hf')) (fun h => Or.inr (h.2.symm ▸ hf'))

#print axioms target_bound

end SharpBounds
