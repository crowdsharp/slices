import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.StrongEdgeColoringGreedyQuadraticCoeffBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : StrongEdgeColoringGreedyQuadraticCoeffBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/strong-edge-coloring-greedy-quadratic-coeff/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Universal Strong Chromatic Index Quadratic Multiplier (χ'_s(G) ≤ ⌈C · Δ²⌉ for All Simple Graphs of Max Degree Δ ≥ 1) (`strong-edge-coloring-greedy-quadratic-coeff`):
    Universal quadratic multiplier C in chi'_s(G) <= ceil(C * Delta^2) across all simple graphs. -/
def StrongEdgeColoringGreedyQuadraticCoeffBound (C : ℝ) : Prop :=
  (5 / 4 : ℝ) ≤ C ∧
  ∀ (n Δ K_col : ℕ) (adj : Fin n → Fin n → Bool),
    1 ≤ Δ → C * ((Δ ^ 2 : ℕ) : ℝ) ≤ (K_col : ℝ) →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, (Finset.univ.filter (fun v => adj u v = true)).card ≤ Δ) →
    ∃ col : {q : Fin n × Fin n // q.1 < q.2} → Fin K_col,
      ∀ e₁ e₂ : {q : Fin n × Fin n // q.1 < q.2},
        e₁ ≠ e₂ →
        adj e₁.val.1 e₁.val.2 = true → adj e₂.val.1 e₂.val.2 = true →
        (e₁.val.1 = e₂.val.1 ∨ e₁.val.1 = e₂.val.2 ∨ e₁.val.2 = e₂.val.1 ∨ e₁.val.2 = e₂.val.2 ∨
         adj e₁.val.1 e₂.val.1 = true ∨ adj e₁.val.1 e₂.val.2 = true ∨
         adj e₁.val.2 e₂.val.1 = true ∨ adj e₁.val.2 e₂.val.2 = true) →
        col e₁ ≠ col e₂

private theorem greedyColor {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (hSym : ∀ a b, R a b → R b a) (S : Finset α) (K : ℕ) (hK : 0 < K)
    (hcap : ∀ a ∈ S, (S.filter (fun b => a ≠ b ∧ R a b)).card < K) :
    ∃ col : α → Fin K, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → R a b → col a ≠ col b := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hK⟩, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | insert a s ha ih =>
    obtain ⟨col,hcol⟩ := ih (fun b hb =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))).trans_lt
        (hcap b (Finset.mem_insert_of_mem hb)))
    let used := (s.filter (fun b => R a b)).image col
    have hu : used.card < (Finset.univ : Finset (Fin K)).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      apply Finset.card_image_le.trans_lt
      apply (Finset.card_le_card ?_).trans_lt (hcap a (Finset.mem_insert_self _ _))
      intro b hb
      obtain ⟨hb,hr⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hb,fun h => ha (h ▸ hb),hr⟩
    obtain ⟨fresh,_,hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
    have avoid (b : α) (hb : b ∈ s) (h : R a b) : fresh ≠ col b := by
      intro he
      exact hfree (he.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hb,h⟩))
    refine ⟨fun b => if b=a then fresh else col b,?_⟩
    intro b hb c hc hne hcR
    rcases Finset.mem_insert.mp hb with rfl | hb
    · have hcs : c ∈ s := (Finset.mem_insert.mp hc).resolve_left (Ne.symm hne)
      simpa only [ite_true,ite_eq_right (Ne.symm hne),eq_self] using avoid c hcs hcR
    · have hba : b ≠ a := fun he => ha (he ▸ hb)
      rcases Finset.mem_insert.mp hc with he | hc
      · subst c
        simpa only [ite_eq_right hba,ite_true,eq_self] using Ne.symm (avoid b hb (hSym b a hcR))
      · have hca : c ≠ a := fun he => ha (he ▸ hc)
        simpa only [ite_eq_right hba,ite_eq_right hca] using hcol b hb c hc hne hcR

theorem target_bound : StrongEdgeColoringGreedyQuadraticCoeffBound (2) := by
  refine ⟨by norm_num,?_⟩
  intro n Δ K adj hΔ hK hloop hsym hdeg
  classical
  let Edge := {q : Fin n × Fin n // q.1 < q.2}
  let E : Finset Edge := Finset.univ.filter (fun q : Edge => adj q.val.1 q.val.2 = true)
  let ends (q : Edge) : Finset (Fin n) := {q.val.1,q.val.2}
  let N (u : Fin n) := Finset.univ.filter (fun v => adj u v = true)
  let inc (w : Fin n) := E.filter (fun q => w ∈ ends q)
  let R (e f : Edge) := ∃ x ∈ ends e, ∃ y ∈ ends f, x=y ∨ adj x y = true
  have hnat : 2*Δ^2 ≤ K := by exact_mod_cast hK
  have hpos : 0 < K := lt_of_lt_of_le (Nat.mul_pos (by decide) (pow_pos (by omega) _)) hnat
  have hR (e f : Edge) (h : R e f) : R f e := by
    obtain ⟨x,hx,y,hy,he | he⟩ := h
    · exact ⟨y,hy,x,hx,Or.inl he.symm⟩
    · exact ⟨y,hy,x,hx,Or.inr ((hsym y x).trans he)⟩
  have hinc (w : Fin n) : (inc w).card ≤ Δ := by
    let other (q : Edge) := if w = q.val.1 then q.val.2 else q.val.1
    have hs (q : Edge) (hq : q ∈ inc w) : q.val = (w,other q) ∨ q.val = (other q,w) := by
      have hx := (Finset.mem_filter.mp hq).2
      simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with h | h
      · exact Or.inl (by simp only [other,h,ite_true,Prod.mk.eta])
      · have hh : w ≠ q.val.1 := fun he => (q.property.ne) (he.symm.trans h)
        exact Or.inr (by dsimp only [other]; rw [ite_eq_right hh, h])
    have hinj : Set.InjOn other (inc w : Set Edge) := by
      intro e he f hf ho
      apply Subtype.ext
      rcases hs e he with he' | he' <;> rcases hs f hf with hf' | hf'
      · rw [he',hf',ho]
      · have h₁ := e.property
        have h₂ := f.property
        rw [he'] at h₁
        rw [hf'] at h₂
        change w < other e at h₁
        change other f < w at h₂
        exact (lt_asymm (ho ▸ h₁) h₂).elim
      · have h₁ := e.property
        have h₂ := f.property
        rw [he'] at h₁
        rw [hf'] at h₂
        change other e < w at h₁
        change w < other f at h₂
        exact (lt_asymm (ho ▸ h₁) h₂).elim
      · rw [he',hf',ho]
    have hsub : (inc w).image other ⊆ N w := by
      intro u hu
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
      have hh := (Finset.mem_filter.mp ((Finset.mem_filter.mp hq).1)).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases hs q hq with he | he
      · rwa [he] at hh
      · rw [he] at hh
        exact (hsym _ _).trans hh
    exact (Finset.card_image_of_injOn hinj).symm.le.trans
      ((Finset.card_le_card hsub).trans (hdeg w))
  have hcap (e : Edge) (he : e ∈ E) :
      (E.filter (fun f => e ≠ f ∧ R e f)).card < K := by
    let T := N e.val.1 ∪ N e.val.2
    let B := T.biUnion inc
    have heAdj := (Finset.mem_filter.mp he).2
    have endsT (z : Fin n) (hz : z ∈ ends e) : z ∈ T := by
      simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hsym _ _).trans heAdj⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heAdj⟩)
    have hb : e ∈ B := by
      have hm : e.val.1 ∈ ends e := Finset.mem_insert_self _ _
      exact Finset.mem_biUnion.mpr ⟨_,endsT _ hm,Finset.mem_filter.mpr ⟨he,hm⟩⟩
    have hsub : E.filter (fun f => e ≠ f ∧ R e f) ⊆ B.erase e := by
      intro f hf
      obtain ⟨hf,hne,hR⟩ := Finset.mem_filter.mp hf
      obtain ⟨x,hx,y,hy,hrel⟩ := hR
      have hyT : y ∈ T := by
        rcases hrel with rfl | ha
        · exact endsT _ hx
        · simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
      exact Finset.mem_erase.mpr ⟨Ne.symm hne,Finset.mem_biUnion.mpr ⟨y,hyT,Finset.mem_filter.mpr ⟨hf,hy⟩⟩⟩
    have hT : T.card ≤ 2*Δ := by
      have hh := (Finset.card_union_le (N e.val.1) (N e.val.2)).trans (Nat.add_le_add (hdeg _) (hdeg _))
      simpa only [T,two_mul] using hh
    have hB : B.card ≤ 2*Δ^2 := by
      calc
        _ ≤ ∑ w ∈ T, (inc w).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ T, Δ := Finset.sum_le_sum fun w _ => hinc w
        _ = T.card * Δ := by simp
        _ ≤ _ := by simpa only [pow_two,Nat.mul_assoc] using Nat.mul_le_mul_right Δ hT
    have hlt : (B.erase e).card < K := by
      rw [Finset.card_erase_of_mem hb]
      have h₁ := Finset.card_pos.mpr (show B.Nonempty from ⟨e,hb⟩)
      omega
    exact (Finset.card_le_card hsub).trans_lt hlt
  obtain ⟨col,hcol⟩ := greedyColor R hR E K hpos hcap
  refine ⟨col,?_⟩
  intro a b hne ha hb hr
  apply hcol a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩) b
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩) hne
  have mem₁ (e : Edge) : e.val.1 ∈ ends e := Finset.mem_insert_self _ _
  have mem₂ (e : Edge) : e.val.2 ∈ ends e := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rcases hr with h | h | h | h | h | h | h | h
  · exact ⟨_,mem₁ a,_,mem₁ b,Or.inl h⟩
  · exact ⟨_,mem₁ a,_,mem₂ b,Or.inl h⟩
  · exact ⟨_,mem₂ a,_,mem₁ b,Or.inl h⟩
  · exact ⟨_,mem₂ a,_,mem₂ b,Or.inl h⟩
  · exact ⟨_,mem₁ a,_,mem₁ b,Or.inr h⟩
  · exact ⟨_,mem₁ a,_,mem₂ b,Or.inr h⟩
  · exact ⟨_,mem₂ a,_,mem₁ b,Or.inr h⟩
  · exact ⟨_,mem₂ a,_,mem₂ b,Or.inr h⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
