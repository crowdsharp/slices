/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-edmonds-matroid-intersection-minimax`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-edmonds-matroid-intersection-minimax/ (exclude .lake/) -/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Edmonds's Two-Matroid Common Independent Set Min-Max Rank Duality Theorem (`summit-edmonds-matroid-intersection-minimax`):
    For any two matroids M₁ = (E, I₁) and M₂ = (E, I₂) on a finite ground set E with submodular rank functions r₁, r₂, the maximum cardinality of a common independent set I ∈ I₁ ∩ I₂ equals min_{U ⊆ E} (r₁(U) + r₂(E \ U))!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-edmonds-matroid-intersection-minimax/`. -/
def target_conjecture : Prop :=
  -- Formalizes Edmonds's Two-Matroid Intersection Min-Max Theorem over finite rank-axiomatized matroids (r1, r2):
  ∀ (n : ℕ) (r₁ r₂ : Finset (Fin n) → ℕ),
    r₁ ∅ = 0 → r₂ ∅ = 0 →
    (∀ X : Finset (Fin n), ∀ e : Fin n, r₁ X ≤ r₁ (insert e X) ∧ r₁ (insert e X) ≤ r₁ X + 1) →
    (∀ X : Finset (Fin n), ∀ e : Fin n, r₂ X ≤ r₂ (insert e X) ∧ r₂ (insert e X) ≤ r₂ X + 1) →
    (∀ X Y : Finset (Fin n), r₁ (X ∩ Y) + r₁ (X ∪ Y) ≤ r₁ X + r₁ Y) →
    (∀ X Y : Finset (Fin n), r₂ (X ∩ Y) + r₂ (X ∪ Y) ≤ r₂ X + r₂ Y) →
    ∃ (I U : Finset (Fin n)),
      r₁ I = I.card ∧ r₂ I = I.card ∧
      I.card = r₁ U + r₂ (Finset.univ \ U)

/- The deletion–contraction proof follows the same argument as Peter Nelson's
   Matroid.Intersection, Apache-2.0, commit d0ad2211eccced8204e04ad03037a6a07a604695.
   This version works directly with rank functions on finite sets. -/

private structure RankOn {α : Type*} [DecidableEq α]
    (E : Finset α) (r : Finset α → ℕ) : Prop where
  zero : r ∅ = 0
  step : ∀ X ⊆ E, ∀ e ∈ E, r X ≤ r (insert e X) ∧ r (insert e X) ≤ r X + 1
  submod : ∀ X ⊆ E, ∀ Y ⊆ E, r (X ∩ Y) + r (X ∪ Y) ≤ r X + r Y

section
variable {α : Type*} [DecidableEq α] {E : Finset α} {r : Finset α → ℕ}

private theorem rank_union_bounds (h : RankOn E r) (A B : Finset α)
    (hA : A ⊆ E) (hB : B ⊆ E) :
    r A ≤ r (A ∪ B) ∧ r (A ∪ B) ≤ r A + B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert b B hb ih =>
    have hbE := hB (Finset.mem_insert_self _ _)
    have hBE := (Finset.subset_insert b B).trans hB
    have hstep := h.step (A ∪ B) (Finset.union_subset hA hBE) b hbE
    have hprev := ih hBE
    rw [← Finset.insert_union_comm, Finset.insert_union, Finset.card_insert_of_notMem hb]
    exact ⟨le_trans hprev.1 hstep.1, by omega⟩

private theorem rank_mono (h : RankOn E r) {A B : Finset α} (hAB : A ⊆ B) (hB : B ⊆ E) :
    r A ≤ r B := by
  simpa [Finset.union_eq_right.mpr hAB] using (rank_union_bounds h A B (hAB.trans hB) hB).1

private theorem rank_le_card (h : RankOn E r) {A : Finset α} (hA : A ⊆ E) : r A ≤ A.card := by
  simpa [h.zero] using (rank_union_bounds h ∅ A (Finset.empty_subset _) hA).2

private theorem indep_subset (h : RankOn E r) {A B : Finset α} (hAB : A ⊆ B) (hB : B ⊆ E)
    (hI : r B = B.card) : r A = A.card := by
  have hbound := (rank_union_bounds h A (B \ A) (hAB.trans hB) (Finset.sdiff_subset.trans hB)).2
  rw [Finset.union_comm, Finset.sdiff_union_of_subset hAB, hI] at hbound
  have hc := Finset.card_sdiff_add_card_eq_card hAB
  have hr := rank_le_card h (hAB.trans hB)
  omega

private theorem rank_zero_of_singletons (h : RankOn E r) (A : Finset α) (hA : A ⊆ E)
    (h0 : ∀ a ∈ A, r {a} = 0) : r A = 0 := by
  induction A using Finset.induction_on with
  | empty => exact h.zero
  | @insert a A ha ih =>
    have haE := hA (Finset.mem_insert_self _ _)
    have hAE := (Finset.subset_insert a A).trans hA
    have hsing : ({a} : Finset α) ⊆ E := Finset.singleton_subset_iff.mpr haE
    have hmono := h.submod {a} hsing A hAE
    rw [Finset.singleton_union] at hmono
    have h0' := h0 a (Finset.mem_insert_self _ _)
    have hprev := ih hAE (fun x hx => h0 x (Finset.mem_insert_of_mem hx))
    omega

private theorem rank_restrict (h : RankOn E r) {F : Finset α} (hFE : F ⊆ E) :
    RankOn F r :=
  ⟨h.zero, fun X hX e he => h.step X (hX.trans hFE) e (hFE he),
    fun X hX Y hY => h.submod X (hX.trans hFE) Y (hY.trans hFE)⟩

private theorem rank_contract (h : RankOn E r) {e : α} (he : e ∈ E)
    (h₁ : r {e} = 1) : RankOn (E.erase e) (fun X => r (insert e X) - 1) := by
  have sub (X : Finset α) (hx : X ⊆ E.erase e) : insert e X ⊆ E :=
    Finset.insert_subset he (hx.trans (Finset.erase_subset _ _))
  have pos (X : Finset α) (hx : X ⊆ E.erase e) : 1 ≤ r (insert e X) := by
    rw [← h₁]
    exact rank_mono h (by simp) (sub X hx)
  constructor
  · change r {e} - 1 = 0
    omega
  · intro X hX a ha
    have hs := h.step (insert e X) (sub X hX) a ((Finset.erase_subset _ _) ha)
    change r (insert e X) - 1 ≤ r (insert e (insert a X)) - 1 ∧
      r (insert e (insert a X)) - 1 ≤ r (insert e X) - 1 + 1
    rw [Finset.insert_comm e a]
    have hp := pos X hX
    omega
  · intro X hX Y hY
    have hs := h.submod (insert e X) (sub X hX) (insert e Y) (sub Y hY)
    rw [← Finset.insert_inter_distrib, ← Finset.insert_union_distrib] at hs
    have hp := pos X hX
    have hq := pos Y hY
    change r (insert e (X ∩ Y)) - 1 + (r (insert e (X ∪ Y)) - 1) ≤
      r (insert e X) - 1 + (r (insert e Y) - 1)
    have hp' := pos (X ∩ Y) (Finset.inter_subset_left.trans hX)
    have hq' := pos (X ∪ Y) (Finset.union_subset hX hY)
    omega

private theorem weak_duality {r₁ r₂ : Finset α → ℕ}
    (h₁ : RankOn E r₁) (h₂ : RankOn E r₂) {I U : Finset α}
    (hIE : I ⊆ E) (hUE : U ⊆ E) (hi₁ : r₁ I = I.card) (hi₂ : r₂ I = I.card) :
    I.card ≤ r₁ U + r₂ (E \ U) := by
  have hleft := indep_subset h₁ (Finset.inter_subset_left (s₁ := I) (s₂ := U)) hIE hi₁
  have hright := indep_subset h₂ (Finset.sdiff_subset (s := I) (t := U)) hIE hi₂
  have hml := rank_mono h₁ (Finset.inter_subset_right (s₁ := I) (s₂ := U)) hUE
  have hmr := rank_mono h₂ (Finset.sdiff_subset_sdiff_left U hIE) (Finset.sdiff_subset (s := E) (t := U))
  have hadd := Finset.card_sdiff_add_card_inter I U
  omega

private theorem intersection_rank (E : Finset α) (r₁ r₂ : Finset α → ℕ)
    (h₁ : RankOn E r₁) (h₂ : RankOn E r₂) :
    ∃ I U : Finset α, I ⊆ E ∧ U ⊆ E ∧ r₁ I = I.card ∧ r₂ I = I.card ∧
      I.card = r₁ U + r₂ (E \ U) := by
  classical
  by_cases hloop : ∀ e ∈ E, r₁ {e} = 0 ∨ r₂ {e} = 0
  · let U := E.filter (fun e => r₁ {e} = 0)
    have hUE : U ⊆ E := Finset.filter_subset _ _
    have hlo : r₁ U = 0 := rank_zero_of_singletons h₁ _ hUE (fun e he => (Finset.mem_filter.mp he).2)
    have hhi : r₂ (E \ U) = 0 := by
      apply rank_zero_of_singletons h₂ _ Finset.sdiff_subset
      intro e he
      obtain ⟨heE, heU⟩ := Finset.mem_sdiff.mp he
      exact (hloop e heE).resolve_left (fun h => heU (Finset.mem_filter.mpr ⟨heE, h⟩))
    exact ⟨∅, U, Finset.empty_subset _, hUE, by simp [h₁.zero], by simp [h₂.zero], by simp [hlo, hhi]⟩
  push Not at hloop
  obtain ⟨e, he, he₁, he₂⟩ := hloop
  have esub : ({e} : Finset α) ⊆ E := Finset.singleton_subset_iff.mpr he
  have e₁ : r₁ {e} = 1 := by have hb := rank_le_card h₁ esub; simp at hb; omega
  have e₂ : r₂ {e} = 1 := by have hb := rank_le_card h₂ esub; simp at hb; omega
  have herr := Finset.erase_subset e E
  have hsmall := Finset.card_erase_lt_of_mem he
  obtain ⟨Id, Ud, hId, hUd, hid₁, hid₂, hd⟩ :=
    intersection_rank (E.erase e) r₁ r₂ (rank_restrict h₁ herr) (rank_restrict h₂ herr)
  obtain ⟨Ic, Uc, hIc, hUc, hic₁, hic₂, hc⟩ :=
    intersection_rank (E.erase e) (fun X => r₁ (insert e X) - 1) (fun X => r₂ (insert e X) - 1)
      (rank_contract h₁ he e₁) (rank_contract h₂ he e₂)
  obtain ⟨hIdE, _⟩ := Finset.subset_erase.mp hId
  obtain ⟨hUdE, hUde⟩ := Finset.subset_erase.mp hUd
  obtain ⟨hIcE, hIce⟩ := Finset.subset_erase.mp hIc
  obtain ⟨hUcE, hUce⟩ := Finset.subset_erase.mp hUc
  have hiE : insert e Ic ⊆ E := Finset.insert_subset he hIcE
  have hiCard := Finset.card_insert_of_notMem hIce
  have hip₁ : 1 ≤ r₁ (insert e Ic) := by rw [← e₁]; exact rank_mono h₁ (by simp) hiE
  have hip₂ : 1 ≤ r₂ (insert e Ic) := by rw [← e₂]; exact rank_mono h₂ (by simp) hiE
  have hi₁ : r₁ (insert e Ic) = (insert e Ic).card := by omega
  have hi₂ : r₂ (insert e Ic) = (insert e Ic).card := by omega
  have htop : insert e (Uc ∪ Ud) ⊆ E :=
    Finset.insert_subset he (Finset.union_subset hUcE hUdE)
  have hbot : Uc ∩ Ud ⊆ E := Finset.inter_subset_left.trans hUcE
  by_contra! hno
  have hstrict (I U : Finset α) (hIE : I ⊆ E) (hUE : U ⊆ E)
      (hI₁ : r₁ I = I.card) (hI₂ : r₂ I = I.card) :
      I.card < r₁ U + r₂ (E \ U) :=
    lt_of_le_of_ne (weak_duality h₁ h₂ hIE hUE hI₁ hI₂) (hno I U hIE hUE hI₁ hI₂)
  have hdlt := hstrict Id (Uc ∩ Ud) hIdE hbot hid₁ hid₂
  have hclt := hstrict (insert e Ic) (insert e (Uc ∪ Ud)) hiE htop hi₁ hi₂
  have hr₁ := h₁.submod (insert e Uc) (Finset.insert_subset he hUcE) Ud hUdE
  rw [Finset.insert_inter_of_notMem hUde, Finset.insert_union] at hr₁
  have hcomplD : E.erase e \ Ud = E \ insert e Ud := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    tauto
  have hcomplC : insert e (E.erase e \ Uc) = E \ Uc := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    by_cases hx : x = e
    · subst x; simp [he, hUce]
    · simp [hx]
  have hcap : (E \ Uc) ∩ (E \ insert e Ud) = E \ insert e (Uc ∪ Ud) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    tauto
  have hcup : (E \ Uc) ∪ (E \ insert e Ud) = E \ (Uc ∩ Ud) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    by_cases hx : x = e
    · subst x; simp [hUce]
    · simp only [hx, false_or]; tauto
  have hr₂ := h₂.submod (E \ Uc) Finset.sdiff_subset (E \ insert e Ud) Finset.sdiff_subset
  rw [hcap, hcup] at hr₂
  rw [hcomplD] at hd
  change Ic.card = r₁ (insert e Uc) - 1 + (r₂ (insert e (E.erase e \ Uc)) - 1) at hc
  rw [hcomplC] at hc
  have hp := rank_mono h₁ (A := {e}) (B := insert e Uc) (by simp) (Finset.insert_subset he hUcE)
  have hq := rank_mono h₂ (A := {e}) (B := E \ Uc) (by simp [he, hUce]) Finset.sdiff_subset
  omega
termination_by E.card

end

theorem target_theorem : target_conjecture := by
  intro n r₁ r₂ hz₁ hz₂ hg₁ hg₂ hs₁ hs₂
  let E : Finset (Fin n) := Finset.univ
  have h₁ : RankOn E r₁ := ⟨hz₁, fun X _ e _ => hg₁ X e, fun X _ Y _ => hs₁ X Y⟩
  have h₂ : RankOn E r₂ := ⟨hz₂, fun X _ e _ => hg₂ X e, fun X _ Y _ => hs₂ X Y⟩
  obtain ⟨I, U, _, _, hi₁, hi₂, h⟩ := intersection_rank E r₁ r₂ h₁ h₂
  exact ⟨I, U, hi₁, hi₂, h⟩

#print axioms target_theorem

end SharpBounds
