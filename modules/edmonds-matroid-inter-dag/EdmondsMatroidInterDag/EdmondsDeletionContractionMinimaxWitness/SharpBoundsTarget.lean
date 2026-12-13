import EdmondsMatroidInterDag.Specs
import Mathlib.Data.Finset.SDiff

namespace EdmondsMatroidInterDag.EdmondsDeletionContractionMinimaxWitness

open Finset

private structure RankRules {α : Type*} [DecidableEq α] (r : Finset α → ℕ) : Prop where
  zero : r ∅ = 0
  step : ∀ X e, r X ≤ r (insert e X) ∧ r (insert e X) ≤ r X + 1
  submod : ∀ X Y, r (X ∩ Y) + r (X ∪ Y) ≤ r X + r Y

private theorem RankRules.mono {α : Type*} [DecidableEq α] {r : Finset α → ℕ}
    (h : RankRules r) {X Y : Finset α} (hXY : X ⊆ Y) : r X ≤ r Y := by
  have hle (Z : Finset α) : r X ≤ r (Z ∪ X) := by
    induction Z using Finset.induction_on with
    | empty => simp
    | insert e T _ ih =>
      rw [insert_union]
      exact ih.trans (h.step _ _).1
  simpa [union_eq_left.mpr hXY] using hle Y

private theorem RankRules.union_le {α : Type*} [DecidableEq α] {r : Finset α → ℕ}
    (h : RankRules r) (X Y : Finset α) : r (X ∪ Y) ≤ r X + Y.card := by
  induction Y using Finset.induction_on with
  | empty => simp
  | insert e T he ih =>
    rw [union_insert, card_insert_of_notMem he]
    have hs := (h.step (X ∪ T) e).2
    omega

private theorem RankRules.le_card {α : Type*} [DecidableEq α] {r : Finset α → ℕ}
    (h : RankRules r) (X : Finset α) : r X ≤ X.card := by
  simpa [h.zero] using h.union_le ∅ X

private theorem RankRules.flat {α : Type*} [DecidableEq α] {r : Finset α → ℕ}
    (h : RankRules r) {X Y : Finset α} {e : α} (hXY : X ⊆ Y)
    (he : r (insert e X) = r X) : r (insert e Y) = r Y := by
  by_cases hy : e ∈ Y
  · rw [insert_eq_of_mem hy]
  have hi : Y ∩ insert e X = X := by
    ext a
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨hay, rfl | hax⟩
      · exact (hy hay).elim
      · exact hax
    · intro hx
      exact ⟨hXY hx, Or.inr hx⟩
  have hu : Y ∪ insert e X = insert e Y := by rw [union_insert, union_eq_left.mpr hXY]
  have hs := h.submod Y (insert e X)
  rw [hi, hu, he] at hs
  have hm := (h.step Y e).1
  omega

private theorem RankRules.contract {α : Type*} [DecidableEq α] {r : Finset α → ℕ}
    (h : RankRules r) (e : α) (he : r {e} = 1) :
    RankRules (fun X => r (insert e X) - 1) := by
  have hpos (X : Finset α) : 1 ≤ r (insert e X) := by
    simpa only [he] using h.mono (singleton_subset_iff.mpr (mem_insert_self e X))
  refine ⟨by simp [he], ?_, ?_⟩
  · intro X f
    rw [insert_comm e f]
    have hs := h.step (insert e X) f
    omega
  · intro X Y
    have hi : insert e (X ∩ Y) = insert e X ∩ insert e Y := by
      ext a
      simp only [mem_insert, mem_inter]
      tauto
    have hu : insert e (X ∪ Y) = insert e X ∪ insert e Y := by
      ext a
      simp only [mem_insert, mem_union]
      tauto
    have hs := h.submod (insert e X) (insert e Y)
    rw [← hi, ← hu] at hs
    have hpX := hpos X
    have hpY := hpos Y
    have hpI := hpos (X ∩ Y)
    have hpU := hpos (X ∪ Y)
    change (r (insert e (X ∩ Y)) - 1) + (r (insert e (X ∪ Y)) - 1) ≤
      (r (insert e X) - 1) + (r (insert e Y) - 1)
    omega

private theorem weakDual {α : Type*} [DecidableEq α] {r₁ r₂ : Finset α → ℕ}
    (h₁ : RankRules r₁) (h₂ : RankRules r₂)
    {I E U : Finset α} (hIE : I ⊆ E) (hI₁ : r₁ I = I.card) (hI₂ : r₂ I = I.card) :
    I.card ≤ r₁ U + r₂ (E \ U) := by
  have hcard := card_sdiff_add_card_eq_card (inter_subset_left : I ∩ U ⊆ I)
  rw [sdiff_inter_self_left] at hcard
  have hp := h₁.union_le (I ∩ U) (I \ U)
  have hq := h₂.union_le (I \ U) (I ∩ U)
  rw [union_comm, sdiff_union_inter, hI₁] at hp
  rw [sdiff_union_inter, hI₂] at hq
  have hle₁ := h₁.mono (inter_subset_right : I ∩ U ⊆ U)
  have hle₂ := h₂.mono (show I \ U ⊆ E \ U from fun _ h => mem_sdiff.mpr ⟨hIE (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩)
  omega

private theorem minmax {α : Type*} [DecidableEq α] (E : Finset α)
    (r₁ r₂ : Finset α → ℕ) (h₁ : RankRules r₁) (h₂ : RankRules r₂) :
    ∃ I U : Finset α, I ⊆ E ∧ U ⊆ E ∧ r₁ I = I.card ∧ r₂ I = I.card ∧
      I.card = r₁ U + r₂ (E \ U) := by
  induction E using Finset.induction_on generalizing r₁ r₂ with
  | empty => exact ⟨∅, ∅, Subset.rfl, Subset.rfl, by simp [h₁.zero], by simp [h₂.zero],
      by simp [h₁.zero, h₂.zero]⟩
  | insert e E he ih =>
    obtain ⟨I, U, hIE, hUE, hI₁, hI₂, hdel⟩ := ih r₁ r₂ h₁ h₂
    have hIE' : I ⊆ insert e E := hIE.trans (subset_insert _ _)
    have hdiff (T : Finset α) : insert e E \ insert e T = E \ T := by rw [insert_sdiff_insert, sdiff_insert_of_notMem he]
    have hdiff' (T : Finset α) (hT : T ⊆ E) :
        insert e E \ T = insert e (E \ T) :=
      insert_sdiff_of_notMem E (fun h => he (hT h))
    by_cases hcheap : ∃ T ⊆ insert e E, I.card = r₁ T + r₂ (insert e E \ T)
    · obtain ⟨T, hT, heq⟩ := hcheap
      exact ⟨I, T, hIE', hT, hI₁, hI₂, heq⟩
    have hstrict {T : Finset α} (hT : T ⊆ insert e E) :
        I.card + 1 ≤ r₁ T + r₂ (insert e E \ T) :=
      Nat.succ_le_of_lt (lt_of_le_of_ne (weakDual h₁ h₂ hIE' hI₁ hI₂)
        (fun h => hcheap ⟨T, hT, h⟩))
    have hUE' : U ⊆ insert e E := hUE.trans (subset_insert _ _)
    have hm₁ := hstrict (insert_subset_insert e hUE)
    have hm₂ := hstrict hUE'
    rw [hdiff] at hm₁
    rw [hdiff' U hUE] at hm₂
    have he₁ : r₁ {e} = 1 := by
      have hle := h₁.le_card {e}
      simp only [card_singleton] at hle
      by_contra hne
      have hz : r₁ (insert e ∅) = r₁ ∅ := by
        change r₁ {e} = r₁ ∅
        rw [h₁.zero]
        omega
      have hf := h₁.flat (empty_subset U) hz
      omega
    have he₂ : r₂ {e} = 1 := by
      have hle := h₂.le_card {e}
      simp only [card_singleton] at hle
      by_contra hne
      have hz : r₂ (insert e ∅) = r₂ ∅ := by
        change r₂ {e} = r₂ ∅
        rw [h₂.zero]
        omega
      have hf := h₂.flat (empty_subset (E \ U)) hz
      omega
    obtain ⟨J, V, hJE, hVE, hJ₁, hJ₂, hcon⟩ :=
      ih _ _ (h₁.contract e he₁) (h₂.contract e he₂)
    change r₁ (insert e J) - 1 = J.card at hJ₁
    change r₂ (insert e J) - 1 = J.card at hJ₂
    change J.card = r₁ (insert e V) - 1 + (r₂ (insert e (E \ V)) - 1) at hcon
    have hf₁ := (h₁.step V e).1
    have hf₂ := (h₂.step (E \ V) e).1
    have hg₁ := (h₁.step V e).2
    have hg₂ := (h₂.step (E \ V) e).2
    have hnonzero₁ : 1 ≤ r₁ (insert e V) := by
      rw [← he₁]
      exact h₁.mono (singleton_subset_iff.mpr (mem_insert_self _ _))
    have hnonzero₂ : 1 ≤ r₂ (insert e (E \ V)) := by
      rw [← he₂]
      exact h₂.mono (singleton_subset_iff.mpr (mem_insert_self _ _))
    have hbig : I.card + 1 ≤ J.card + 1 := by
      by_cases hV₁ : r₁ (insert e V) = r₁ V
      · by_cases hV₂ : r₂ (insert e (E \ V)) = r₂ (E \ V)
        · have f₁ := h₁.flat (subset_union_right : V ⊆ U ∪ V) hV₁
          have f₂ := h₂.flat
            (show E \ V ⊆ E \ (U ∩ V) from fun _ h =>
              mem_sdiff.mpr ⟨(mem_sdiff.mp h).1, fun hi => (mem_sdiff.mp h).2 (mem_inter.mp hi).2⟩)
            hV₂
          have hUV : U ∪ V ⊆ E := union_subset hUE hVE
          have hInt : U ∩ V ⊆ E := inter_subset_left.trans hUE
          have hb₁ := hstrict (insert_subset_insert e hUV)
          have hb₂ := hstrict (hInt.trans (subset_insert e E))
          rw [hdiff, f₁] at hb₁
          rw [hdiff' _ hInt, f₂] at hb₂
          have hs₁ := h₁.submod U V
          have hs₂ := h₂.submod (E \ U) (E \ V)
          rw [← sdiff_inter_distrib_right, ← sdiff_union_distrib] at hs₂
          omega
        · have hb := hstrict (insert_subset_insert e hVE)
          rw [hdiff] at hb
          omega
      · have hb := hstrict (hVE.trans (subset_insert e E))
        rw [hdiff' V hVE] at hb
        omega
    have hcardJ : (insert e J).card = J.card + 1 := card_insert_of_notMem (fun h => he (hJE h))
    have hj₁ : 1 ≤ r₁ (insert e J) := by
      rw [← he₁]
      exact h₁.mono (singleton_subset_iff.mpr (mem_insert_self _ _))
    have hj₂ : 1 ≤ r₂ (insert e J) := by
      rw [← he₂]
      exact h₂.mono (singleton_subset_iff.mpr (mem_insert_self _ _))
    have hJ₁' : r₁ (insert e J) = (insert e J).card := by omega
    have hJ₂' : r₂ (insert e J) = (insert e J).card := by omega
    have hJhi := weakDual h₁ h₂ (insert_subset_insert e hJE) (U := insert e U) hJ₁' hJ₂'
    rw [hdiff] at hJhi
    have hu := (h₁.step U e).2
    refine ⟨insert e J, insert e U, insert_subset_insert e hJE, insert_subset_insert e hUE,
      hJ₁', hJ₂', ?_⟩
    rw [hdiff]
    omega

theorem edmonds_del_contr_ok : Specs.EdmondsDeletionContractionMinimaxWitnessSpec := by
  classical
  intro n r₁ r₂ h₁ h₂ s₁ s₂ m₁ m₂
  obtain ⟨I, U, _, _, hi₁, hi₂, heq⟩ := minmax univ r₁ r₂ ⟨h₁, s₁, m₁⟩ ⟨h₂, s₂, m₂⟩
  exact ⟨I, U, hi₁, hi₂, heq⟩

#print axioms edmonds_del_contr_ok
end EdmondsMatroidInterDag.EdmondsDeletionContractionMinimaxWitness
