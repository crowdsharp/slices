/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-freiman-3k-minus-4-integer-doubling`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-freiman-3k-minus-4-integer-doubling/ (exclude .lake/) -/


import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith


open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Freiman's 3|A| − 4 Small-Doubling 1D Integer Sumset Arithmetic-Progression Theorem (`summit-freiman-3k-minus-4-integer-doubling`):
    Every finite set A ⊂ ℤ of cardinality k = |A| ≥ 3 with small doubling |A + A| = 2k − 1 + b ≤ 3k − 4 (0 ≤ b ≤ k − 3) is contained in a single arithmetic progression of length at most k + b = |A + A| − k + 1!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-freiman-3k-minus-4-integer-doubling/`. -/
def target_conjecture : Prop :=
  ∀ (A : Finset ℤ),
    3 ≤ A.card →
    let sumA := (A.product A).image (fun p => p.1 + p.2)
    sumA.card ≤ 3 * A.card - 4 →
    ∃ (a₀ : ℤ) (d L : ℕ),
      1 ≤ d ∧ L ≤ sumA.card - A.card + 1 ∧
      ∀ x ∈ A, ∃ j : ℕ, j < L ∧ x = a₀ + (j : ℤ) * (d : ℤ)

end SharpBounds

set_option maxHeartbeats 400000

/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies
-/


/-!
# Stabilizer of a finset

This file defines the stabilizer of a finset of a group as a finset.

## Main declarations

* `FreimanKneser.mulStab`: The stabilizer of a **nonempty** finset as a finset.
-/


open Function MulAction
open scoped Pointwise

namespace FreimanKneser
open Finset
variable {ι α : Type*}




section Group
variable [Group α] [DecidableEq α] {s t : Finset α} {a : α}

@[to_additive]
instance (s : Finset α) : DecidablePred (· ∈ stabilizer α (s : Set α)) :=
  fun a ↦ decidable_of_iff (a ∈ stabilizer α s) (by simp)

/-- The stabilizer of `s` as a finset. As an exception, this sends `∅` to `∅`. -/
@[to_additive /-- The stabilizer of `s` as a finset. As an exception, this sends `∅` to `∅`. -/]
def mulStab (s : Finset α) : Finset α := {a ∈ s / s | a • s = s}

@[to_additive (attr := simp)]
lemma mem_mulStab (hs : s.Nonempty) : a ∈ (mulStab s) ↔ a • s = s := by
  rw [mulStab, mem_filter, mem_div, and_iff_right_of_imp]
  obtain ⟨b, hb⟩ := hs
  exact fun h ↦ ⟨_, by rw [← h]; exact smul_mem_smul_finset hb, _, hb, mul_div_cancel_right _ _⟩

@[to_additive]
lemma mulStab_subset_div : (mulStab s) ⊆ s / s := filter_subset _ _

@[to_additive]
lemma mulStab_subset_div_right (ha : a ∈ s) : (mulStab s) ⊆ s / {a} := by
  refine fun b hb ↦ mem_div.2 ⟨_, ?_, _, mem_singleton_self _, mul_div_cancel_right _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rw [← hb]
  exact smul_mem_smul_finset ha

@[to_additive (attr := simp)]
lemma coe_mulStab (hs : s.Nonempty) : ((mulStab s) : Set α) = stabilizer α (s : Set α) := by
  ext; simp [mem_mulStab hs]

@[to_additive]
lemma mem_mulStab_iff_subset_smul_finset (hs : s.Nonempty) : a ∈ (mulStab s) ↔ s ⊆ a • s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_subset_smul_finset]

@[to_additive]
lemma mem_mulStab_iff_smul_finset_subset (hs : s.Nonempty) : a ∈ (mulStab s) ↔ a • s ⊆ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_smul_finset_subset]

@[to_additive]
lemma mem_mulStab' (hs : s.Nonempty) : a ∈ (mulStab s) ↔ ∀ ⦃b⦄, b ∈ s → a • b ∈ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset, mem_stabilizer_finset']

@[to_additive (attr := simp)]
lemma mulStab_empty : mulStab (∅ : Finset α) = ∅ := by simp [mulStab]

@[to_additive (attr := simp)]
lemma mulStab_singleton (a : α) : mulStab ({a} : Finset α) = 1 := by
  simp [mulStab, singleton_one, filter_true_of_mem]

@[to_additive]
lemma nonempty_of_mulStab : (mulStab s).Nonempty → s.Nonempty := by
  simp_rw [nonempty_iff_ne_empty, not_imp_not]; rintro rfl; exact mulStab_empty

@[to_additive (attr := simp)]
lemma one_mem_mulStab : (1 : α) ∈ (mulStab s) ↔ s.Nonempty :=
  ⟨fun h ↦ nonempty_of_mulStab ⟨_, h⟩, fun h ↦ (mem_mulStab h).2 <| one_smul _ _⟩

@[to_additive] alias ⟨_, nonempty_one_mem_mulStab⟩ := one_mem_mulStab

@[to_additive]
lemma nonempty_mulStab (h : s.Nonempty) : (mulStab s).Nonempty := ⟨_, (nonempty_one_mem_mulStab h)⟩

@[to_additive (attr := simp)]
lemma mulStab_nonempty : (mulStab s).Nonempty ↔ s.Nonempty := ⟨nonempty_of_mulStab, nonempty_mulStab⟩

@[to_additive (attr := simp)]
lemma card_mulStab_eq_one : #(mulStab s) = 1 ↔ (mulStab s) = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, card_one]⟩
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  rw [ha]
  rw [eq_singleton_iff_nonempty_unique_mem, mulStab_nonempty, ← one_mem_mulStab] at ha
  rw [← ha.2 _ ha.1, singleton_one]

@[to_additive]
lemma nonempty_mulStab_nontrivial (h : s.Nonempty) : (mulStab s).Nontrivial ↔ (mulStab s) ≠ 1 :=
  nontrivial_iff_ne_singleton (nonempty_one_mem_mulStab h)

@[to_additive]
lemma subset_mulStab_mul_left (ht : t.Nonempty) : (mulStab s) ⊆ (mulStab (s * t)) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  simp_rw [subset_iff, mem_mulStab hs, mem_mulStab (hs.mul ht)]
  rintro a h
  rw [← smul_mul_assoc, h]

@[to_additive (attr := simp)]
lemma mulStab_mul (s : Finset α) : (mulStab s) * s = s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact mul_empty _
  · simp only [← coe_inj, hs, coe_mul, coe_mulStab, stabilizer_mul_self]

@[to_additive]
lemma mul_subset_right_iff (ht : t.Nonempty) : s * t ⊆ t ↔ s ⊆ (mulStab t) := by
  simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_subset,
    ← mem_mulStab_iff_smul_finset_subset ht, subset_iff]

@[to_additive]
lemma mul_subset_right : s ⊆ (mulStab t) → s * t ⊆ t := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  · exact (mul_subset_right_iff ht).2

@[to_additive]
lemma smul_mulStab (ha : a ∈ (mulStab s)) : a • (mulStab s) = (mulStab s) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe] at ha
  rw [← coe_inj, coe_smul_finset, coe_mulStab hs, smul_coe_set ha]

@[to_additive (attr := simp)]
lemma mulStab_mul_mulStab (s : Finset α) : (mulStab s) * (mulStab s) = (mulStab s) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_congr rfl fun _ ↦ smul_mulStab,
      ← sup_eq_biUnion, sup_const (nonempty_mulStab hs)]

@[to_additive]
lemma inter_mulStab_subset_mulStab_union : (mulStab s) ∩ (mulStab t) ⊆ (mulStab (s ∪ t)) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  intro x hx
  rw [mem_mulStab (hs.mono subset_union_left), smul_finset_union,
    (mem_mulStab hs).mp (mem_of_mem_inter_left hx),
    (mem_mulStab ht).mp (mem_of_mem_inter_right hx)]

end Group

variable [CommGroup α] [DecidableEq α] {s t : Finset α} {a : α}

@[to_additive]
lemma mulStab_subset_div_left (ha : a ∈ s) : (mulStab s) ⊆ {a} / s := by
  refine fun b hb ↦ mem_div.2 ⟨_, mem_singleton_self _, _, ?_, div_div_cancel _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rwa [← hb, ← inv_smul_mem_iff, smul_eq_mul, inv_mul_eq_div] at ha

@[to_additive]
lemma subset_mulStab_mul_right (hs : s.Nonempty) : (mulStab t) ⊆ (mulStab (s * t)) := by
  rw [mul_comm]; exact subset_mulStab_mul_left hs

@[to_additive (attr := simp)]
lemma mul_mulStab (s : Finset α) : s * (mulStab s) = s := by rw [mul_comm]; exact mulStab_mul _

@[to_additive (attr := simp)]
lemma mul_mulStab_mul_mul_mul_mulStab_mul :
    s * (mulStab (s * t)) * (t * (mulStab (s * t))) = s * t := by
  rw [mul_mul_mul_comm, mulStab_mul_mulStab, mul_mulStab]

@[to_additive]
lemma smul_finset_mulStab_subset (ha : a ∈ s) : a • (mulStab s) ⊆ s :=
  (smul_finset_subset_smul ha).trans (mul_mulStab s).subset

@[to_additive]
lemma mul_subset_left_iff (hs : s.Nonempty) : s * t ⊆ s ↔ t ⊆ (mulStab s) := by
  rw [mul_comm, mul_subset_right_iff hs]

@[to_additive]
lemma mul_subset_left : t ⊆ (mulStab s) → s * t ⊆ s := by rw [mul_comm]; exact mul_subset_right

@[to_additive (attr := simp)]
lemma mulStab_idem (s : Finset α) : (mulStab (mulStab s)) = (mulStab s) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← coe_inj, coe_mulStab hs, coe_mulStab (nonempty_mulStab hs), coe_mulStab hs]
  simp

@[to_additive (attr := simp)]
lemma mulStab_smul (a : α) (s : Finset α) : (mulStab (a • s)) = (mulStab s) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.smul_finset, stabilizer_coe_finset,
    stabilizer_coe_finset, stabilizer_smul_eq_right]

@[to_additive]
lemma mulStab_image_coe_quotient (hs : s.Nonempty) :
    (mulStab (s.image (↑) : Finset (α ⧸ stabilizer α (s : Set α)))) = 1 := by
  simp_rw [← coe_inj, coe_mulStab (hs.image _), coe_image, coe_one]
  rw [stabilizer_image_coe_quotient, Subgroup.coe_bot, Set.singleton_one]

@[to_additive]
lemma preimage_image_quotientMk_stabilizer_eq_mul_mulStab (ht : t.Nonempty) (s : Finset α) :
    QuotientGroup.mk ⁻¹' ((Set.image ((↑) : α → α ⧸ (stabilizer α (t : Set α))) s)) = s * (mulStab t) := by
  rw [QuotientGroup.preimage_image_mk_eq_mul, coe_mulStab ht, stabilizer_coe_finset]

omit [DecidableEq α] in
@[to_additive]
lemma preimage_image_quotientMk_mulStabilizer (s : Finset α) :
    QuotientGroup.mk ⁻¹' ((Set.image ((↑) : α → α ⧸ (stabilizer α (s : Set α))) s)) = s := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab hs s, ← coe_mul, mul_mulStab]

@[to_additive]
lemma pairwiseDisjoint_smul_finset_mulStab (s : Finset α) :
    (Set.range fun a : α ↦ a • (mulStab s)).PairwiseDisjoint id := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp only [onFun, id_eq]
  simp_rw [← disjoint_coe, ← coe_injective.ne_iff, coe_smul_finset, coe_mulStab hs]
  exact fun h ↦ isBlock_subgroup h

@[to_additive]
lemma disjoint_smul_finset_mulStab_mul_mulStab :
    ¬a • (mulStab s) ⊆ t * (mulStab s) → Disjoint (a • (mulStab s)) (t * (mulStab s)) := by
  simp_rw [@not_imp_comm (_ ≤ _), ← smul_eq_mul, ← biUnion_smul_finset, disjoint_biUnion_right,
    Classical.not_forall]
  rintro ⟨b, hb, h⟩
  rw [(pairwiseDisjoint_smul_finset_mulStab s).eq (Set.mem_range_self _) (Set.mem_range_self _) h]
  exact subset_biUnion_of_mem (· • mulStab s) hb

@[to_additive]
lemma card_mulStab_dvd_card_mul_mulStab (s t : Finset α) : #(mulStab t) ∣ #(s * (mulStab t)) :=
  card_dvd_card_smul_right <|
    (pairwiseDisjoint_smul_finset_mulStab t).subset <| Set.image_subset_range _ _

@[to_additive]
lemma card_mulStab_dvd_card (s : Finset α) : #(mulStab s) ∣ #s := by
  simpa only [mul_mulStab] using (card_mulStab_dvd_card_mul_mulStab s) s

@[to_additive]
lemma card_mulStab_le_card : #(mulStab s) ≤ #s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · rfl
  · exact Nat.le_of_dvd hs.card_pos (card_mulStab_dvd_card s)

/-- A fintype instance for the stabilizer of a nonempty finset `s` in terms of `(mulStab s)`. -/
@[to_additive (attr := implicit_reducible)
/-- A fintype instance for the stabilizer of a nonempty finset `s` in terms of `s.addStab`. -/]
private def fintypeStabilizerOfMulStab (hs : s.Nonempty) : Fintype (stabilizer α s) where
  elems := (mulStab s).attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩
  complete a := mem_map.2
    ⟨⟨_, (mem_mulStab hs).2 a.2⟩, mem_attach _ ⟨_, (mem_mulStab hs).2 a.2⟩, Subtype.ext rfl⟩

@[to_additive]
lemma card_mulStab_dvd_card_mulStab (hs : s.Nonempty) (h : (mulStab s) ⊆ (mulStab t)) :
    #(mulStab s) ∣ #(mulStab t) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  rw [← coe_subset, coe_mulStab hs, coe_mulStab ht, SetLike.coe_subset_coe] at h
  let : Fintype (stabilizer α s) := fintypeStabilizerOfMulStab hs
  let : Fintype (stabilizer α t) := fintypeStabilizerOfMulStab ht
  convert Subgroup.card_dvd_of_le h using 1
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #((mulStab s).attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩)
    simp
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #((mulStab t).attach.map
      ⟨Subtype.map id fun _ ↦ (mem_mulStab ht).1, Subtype.map_injective _ injective_id⟩)
    simp

/-- A version of Lagrange's theorem. -/
@[to_additive /-- A version of Lagrange's theorem. -/]
lemma card_mulStab_mul_card_image_coe' (s t : Finset α)
    [DecidableEq (α ⧸ stabilizer α (t : Set α))] :
    #(mulStab t) * #((Finset.image ((↑) : α → α ⧸ (stabilizer α (t : Set α))) s)) = #(s * (mulStab t)) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ ((Set.image ((↑) : α → α ⧸ (stabilizer α (t : Set α))) s))
  have that : ↥(stabilizer α (t : Set α)) = ↥(mulStab t) := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab ht, Finset.coe_sort_coe]
  have temp := this.trans ((Equiv.cast that).prodCongr (Equiv.refl _))
  rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab ht] at temp
  simpa only [coe_sort_coe, ← coe_mul, Fintype.card_prod, Fintype.card_coe, Fintype.card_ofFinset,
    toFinset_coe, mem_image, Set.mem_image, mem_coe, forall_const, eq_comm]
    using Fintype.card_congr temp

@[to_additive]
lemma card_mul_card_eq_mulStab_card_mul_coe (s t : Finset α) :
    #(s * t) = #(mulStab (s * t)) * #((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (s * t))) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ <|
    (Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) ↑(s * t))
  have that : ↥(stabilizer α (↑(s * t) : Set α)) = ↥(mulStab (s * t)) := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  have temp := this.trans <| (Equiv.cast that).prodCongr (Equiv.refl _)
  rw [preimage_image_quotientMk_mulStabilizer] at temp
  simpa [-coe_mul] using Fintype.card_congr temp

/-- A version of Lagrange's theorem. -/
@[to_additive /-- A version of Lagrange's theorem. -/]
lemma card_mulStab_mul_card_image_coe (s t : Finset α) :
    #(mulStab (s * t)) *
      #(((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t))) =
        #(s * t) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  let this := QuotientGroup.preimageMkEquivSubgroupProdSet (stabilizer α (↑(s * t) : Set α))
    (((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t)))
  have image_coe_mul :
    ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (↑(s * t) : Set α))) =
      ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t)) := by
    simpa [coe_mul] using Set.image_mul (QuotientGroup.mk' (stabilizer α (↑(s * t) : Set α)))
  rw [← image_coe_mul, preimage_image_quotientMk_mulStabilizer, image_coe_mul] at this
  have that :
    (stabilizer α (↑(s * t) : Set α) ×
      ↥(((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t)))) =
      ((mulStab (s * t)) ×
        ↥(((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t)))) := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  let temp := this.trans (Equiv.cast that)
  replace temp := Fintype.card_congr temp
  simp only [Fintype.card_prod, Fintype.card_coe] at temp
  have h1 : Fintype.card ((s * t : Finset α) : Set α) = Fintype.card (s * t) := by congr
  have h2 : ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t)) =
    ↑(((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t))) := by simp
  have h3 :
    Fintype.card (((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t))) =
      Fintype.card (((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) *
        ((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t))) := by
    simp_rw [h2]
    congr
  simp only [h1, h3, Fintype.card_coe] at temp
  rw [temp]

@[to_additive]
lemma subgroup_mul_card_eq_mul_of_mul_stab_subset (s : Subgroup α) [DecidablePred (· ∈ s)]
    (t : Finset α) (hst : (s : Set α) ⊆ (mulStab t)) : Nat.card s * #((Finset.image ((↑) : α → α ⧸ s) t)) = #t := by
  suffices h : (t : Set α) * s = t by
    simpa [h, eq_comm] using s.card_mul_eq_card_subgroup_mul_card_quotient  t
  apply Set.Subset.antisymm (Set.Subset.trans (Set.mul_subset_mul_left hst) _)
  · intro x
    rw [Set.mem_mul]
    aesop
  · rw [← coe_mul, mul_mulStab]

@[to_additive]
lemma mulStab_quotient_commute_subgroup (s : Subgroup α) [DecidablePred (· ∈ s)] (t : Finset α)
    (hst : (s : Set α) ⊆ (mulStab t)) : ((Finset.image ((↑) : α → α ⧸ s) (mulStab t))) = (mulStab ((Finset.image ((↑) : α → α ⧸ s) t))) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have hti : (image (QuotientGroup.mk (s := s)) t).Nonempty := by aesop
  ext x;
  simp only [mem_image, mem_mulStab hti]
  constructor
  · rintro ⟨a, hax⟩
    rw [← hax.2]
    ext z
    simp only [mem_smul_finset, mem_image, smul_eq_mul, exists_exists_and_eq_and]
    constructor
    · rintro ⟨b, hbt, hbaz⟩
      use (b * a)
      rw [← mul_mulStab t]
      refine ⟨mul_mem_mul hbt hax.1, ?_⟩
      rw [← hbaz, QuotientGroup.mk_mul, mul_comm]
    · rintro ⟨b, hbt, hbz⟩
      rw [← hbz, ← mul_mulStab t, mul_comm]
      use a⁻¹ * b
      refine ⟨mul_mem_mul ?_ hbt, by simp⟩
      rw [← mem_coe, coe_mulStab ht]
      aesop
  · intro hx
    have : s ≤ stabilizer α t := by aesop
    obtain ⟨y, hyx⟩ := Quotient.exists_rep x
    refine ⟨y, (mem_mulStab_iff_subset_smul_finset ht).mpr ?_, by simpa⟩
    intros z hzt
    replace hx : image QuotientGroup.mk (y • t) = image (QuotientGroup.mk (s := s)) t := by
      rw [← hx, ← hyx]
      exact image_smul_comm QuotientGroup.mk y t (congrFun rfl)
    have hyz : QuotientGroup.mk z ∈ image (QuotientGroup.mk (s := s)) (y • t) := by aesop
    simp only [mem_image] at hyz
    obtain ⟨a, ha, hayz⟩ := hyz
    obtain ⟨b, hbt, haby⟩ := mem_smul_finset.mp ha
    subst a
    rw [QuotientGroup.eq, smul_eq_mul] at hayz
    replace : ∃ c ∈ mulStab t, (y • b)⁻¹ * z = c := by aesop
    obtain ⟨c, hct, hcbyz⟩ := this
    rw [inv_mul_eq_iff_eq_mul] at hcbyz
    rw [hcbyz, smul_mul_assoc, mul_comm, ← smul_eq_mul]
    exact smul_mem_smul_finset ((mem_mulStab' ht).mp hct hbt)

end FreimanKneser

/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies
-/


/-!
# Kneser's addition theorem

This file proves Kneser's theorem. This states that `|s + H| + |t + H| - |H| ≤ |s + t|` where `s`,
`t` are finite nonempty sets in a commutative group and `H` is the stabilizer of `s + t`. Further,
if the inequality is strict, then we in fact have `|s + H| + |t + H| ≤ |s + t|`.

## Main declarations

* `Finset.mul_kneser`: Kneser's theorem.
* `Finset.mul_strict_kneser`: Strict Kneser theorem.

## References

* [Imre Ruzsa, *Sumsets and structure*][ruzsa2009]
* Matt DeVos, *A short proof of Kneser's addition theorem*
-/


open Function MulAction
open scoped Pointwise

variable {α : Type*} [CommGroup α] [DecidableEq α] {s s' t t' C : Finset α} {a b : α}

namespace FreimanKneser
open Finset

/-! ### Auxiliary results -/

@[to_additive]
lemma mulStab_mul_ssubset_mulStab (hs₁ : (s ∩ a • (mulStab C)).Nonempty)
    (ht₁ : (t ∩ b • (mulStab C)).Nonempty) (hab : ¬(a * b) • (mulStab C) ⊆ s * t) :
    (mulStab (s ∩ a • (mulStab C) * (t ∩ b • (mulStab C)))) ⊂ (mulStab C) := by
  have hCne : C.Nonempty := by
    contrapose! hab
    simp only [hab, mulStab_empty, smul_finset_empty, empty_subset]
  obtain ⟨x, hx⟩ := hs₁
  obtain ⟨y, hy⟩ := ht₁
  obtain ⟨c, hc, hac⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hx)
  obtain ⟨d, hd, had⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hy)
  have hsubset : (mulStab (s ∩ a • (mulStab C) * (t ∩ b • (mulStab C)))) ⊆ (mulStab C) := by
    have hxymem : x * y ∈ s ∩ a • (mulStab C) * (t ∩ b • (mulStab C)) := mul_mem_mul hx hy
    apply subset_trans (mulStab_subset_div_right hxymem)
    have : s ∩ a • (mulStab C) * (t ∩ b • (mulStab C)) ⊆ (x * y) • (mulStab C) := by
      apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
      rw [smul_mul_smul_comm]
      rw [← hac, ← had, smul_mul_smul_comm, smul_assoc]
      apply smul_finset_subset_smul_finset
      rw [← smul_smul]
      rw [mul_subset_iff]
      intro x hx y hy
      rw [smul_mulStab hd, smul_mulStab hc, mem_mulStab hCne, ← smul_smul,
        (mem_mulStab hCne).mp hy, (mem_mulStab hCne).mp hx]
    apply subset_trans (div_subset_div_right this) _
    simp [singleton_mul, div_eq_inv_mul, smul_smul, mul_assoc]
  have : (a * b) • (mulStab C) = (a * c * (b * d)) • (mulStab C) := by
    rw [smul_eq_iff_eq_inv_smul, ← smul_assoc, smul_eq_mul, mul_assoc, mul_comm c _, ← mul_assoc, ←
      mul_assoc, ← mul_assoc, mul_assoc _ a b, inv_mul_cancel (a * b), one_mul, ← smul_eq_mul,
      smul_assoc, smul_mulStab hc, smul_mulStab hd]
  have hsub : s ∩ a • (mulStab C) * (t ∩ b • (mulStab C)) ⊆ (a * b) • (mulStab C) := by
    apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  have hxy : x * y ∈ s ∩ a • (mulStab C) * (t ∩ b • (mulStab C)) := mul_mem_mul hx hy
  rw [this] at hsub
  rw [this] at hab
  obtain ⟨z, hz, hzst⟩ := not_subset.1 hab
  obtain ⟨w, hw, hwz⟩ := mem_smul_finset.mp hz
  refine (Finset.ssubset_iff_of_subset hsubset).mpr ⟨w, hw, ?_⟩
  rw [mem_mulStab' ⟨x * y, hxy⟩]
  push Not
  refine ⟨a * c * (b * d), by simp_all, ?_⟩
  rw [smul_eq_mul, mul_comm w, ← smul_eq_mul (b := w), hwz]
  exact notMem_mono (mul_subset_mul inter_subset_left inter_subset_left) hzst

@[to_additive]
lemma mulStab_union (hs₁ : (s ∩ a • (mulStab C)).Nonempty) (ht₁ : (t ∩ b • (mulStab C)).Nonempty)
    (hab : ¬(a * b) • (mulStab C) ⊆ s * t)
    (hC : Disjoint C (s ∩ a • (mulStab C) * (t ∩ b • (mulStab C)))) :
    (mulStab (C ∪ s ∩ a • (mulStab C) * (t ∩ b • (mulStab C)))) =
      (mulStab (s ∩ a • (mulStab C) * (t ∩ b • (mulStab C)))) := by
  obtain rfl | hCne := C.eq_empty_or_nonempty
  · simp
  refine
    ((subset_inter (mulStab_mul_ssubset_mulStab hs₁ ht₁ hab).subset Subset.rfl).trans
          inter_mulStab_subset_mulStab_union).antisymm'
      fun x hx => ?_
  replace hx := (mem_mulStab <| (hs₁.mul ht₁).mono subset_union_right).mp hx
  rw [smul_finset_union] at hx
  suffices hxC : x ∈ (mulStab C) by
    rw [(mem_mulStab hCne).mp hxC] at hx
    rw [mem_mulStab_iff_subset_smul_finset (hs₁.mul ht₁)]
    exact hC.symm.left_le_of_le_sup_left (le_sup_right.trans hx.ge)
  rw [mem_mulStab_iff_smul_finset_subset hCne]
  obtain h | h := disjoint_or_nonempty_inter (x • C) (s ∩ a • (mulStab C) * (t ∩ b • (mulStab C)))
  · exact h.left_le_of_le_sup_right (le_sup_left.trans_eq hx)
  have hUn :
    ((C.biUnion fun y => x • y • (mulStab C)) ∩
        (s ∩ a • (mulStab C) * (t ∩ b • (mulStab C)))).Nonempty := by
    have : (x • C.biUnion fun y => y • (mulStab C)) = C.biUnion fun y => x • y • (mulStab C) :=
      biUnion_image
    simpa [← this]
  simp_rw [biUnion_inter, biUnion_nonempty, ← smul_assoc, smul_eq_mul] at hUn
  obtain ⟨y, hy, hyne⟩ := hUn
  have hxyCsubC : (x * y) • (mulStab C) ⊆ x • C := by
    rw [← smul_eq_mul, smul_assoc, smul_finset_subset_smul_finset_iff]
    exact smul_finset_mulStab_subset hy
  have hxyC : Disjoint ((x * y) • (mulStab C)) C := by
    convert disjoint_smul_finset_mulStab_mul_mulStab fun hxyC => _
    · exact (mul_mulStab C).symm
    rw [mul_mulStab] at hxyC
    exact hyne.not_disjoint (hC.mono_left hxyC)
  have hxysub : (x * y) • (mulStab C) ⊆ s ∩ a • (mulStab C) * (t ∩ b • (mulStab C)) :=
    hxyC.left_le_of_le_sup_left (hxyCsubC.trans <| subset_union_left.trans hx.subset)
  suffices s ∩ a • (mulStab C) * (t ∩ b • (mulStab C)) ⊂ (a * b) • (mulStab C) by
    have := (card_le_card hxysub).not_gt ((card_lt_card this).trans_eq ?_)
    cases this
    simp_rw [card_smul_finset]
  apply ssubset_of_subset_not_subset
  · refine (mul_subset_mul inter_subset_right inter_subset_right).trans ?_
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  · contrapose hab
    exact hab.trans (mul_subset_mul inter_subset_left inter_subset_left)

@[to_additive]
lemma mul_aux1
    (ih : #(s' * (mulStab (s' * t'))) + #(t' * (mulStab (s' * t'))) ≤ #(s' * t') + #(mulStab (s' * t')))
    (hconv : #(s ∩ t) + #((s ∪ t) * (mulStab C)) ≤ #C + #(mulStab C))
    (hnotconv :
      #(C ∪ s' * t') + #(mulStab (C ∪ s' * t')) < #(s ∩ t) + #((s ∪ t) * (mulStab (C ∪ s' * t'))))
    (hCun : (mulStab (C ∪ s' * t')) = (mulStab (s' * t'))) (hdisj : Disjoint C (s' * t')) :
    (#((s ∪ t) * (mulStab C)) - #((s ∪ t) * (mulStab (s' * t'))) : ℤ) <
      #(mulStab C) - #(s' * (mulStab (s' * t'))) - #(t' * (mulStab (s' * t'))) := by
  set H := (mulStab C)
  set H' := (mulStab (s' * t'))
  set C' := C ∪ s' * t'
  zify at hconv hnotconv ih
  calc
    (#((s ∪ t) * H) - #((s ∪ t) * H') : ℤ) < #C + #H - #(s ∩ t) - (#C' + #H' - #(s ∩ t)) := by
      rw [← hCun]
      linarith [hconv, hnotconv]
    _ = #H - #(s' * t') - #H' := by
      rw [card_union_of_disjoint hdisj, Int.natCast_add]
      abel
    _ ≤ #H - #(s' * H') - #(t' * H') := by linarith [ih]

@[to_additive]
lemma disjoint_smul_mulStab (hst : s ⊆ t) (has : ¬a • (mulStab s) ⊆ t) :
    Disjoint s (a • (mulStab s)) := by
  suffices Disjoint (a • (mulStab s)) (s * (mulStab s)) by
    simpa [mul_comm, disjoint_comm, mulStab_mul]
  apply disjoint_smul_finset_mulStab_mul_mulStab
  rw [mul_comm, mulStab_mul]
  contrapose has
  exact subset_trans has hst

@[to_additive]
lemma disjoint_mul_sub_card_le {a : α} (b : α) {s t C : Finset α} (has : a ∈ s)
    (hsC : Disjoint t (a • (mulStab C)))
    (hst : (mulStab (s ∩ a • (mulStab C) * (t ∩ b • (mulStab C)))) ⊆ (mulStab C)) :
    (#(mulStab C) : ℤ) -
        #(s ∩ a • (mulStab C) * (mulStab (s ∩ a • (mulStab C) * (t ∩ b • (mulStab C))))) ≤
      #((s ∪ t) * (mulStab C)) -
        #((s ∪ t) * (mulStab (s ∩ a • (mulStab C) * (t ∩ b • (mulStab C))))) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#(mulStab C) : ℤ) -
          #(s ∩ a • (mulStab C) * (mulStab (s ∩ a • (mulStab C) * (t ∩ b • (mulStab C))))) =
        #(a • (mulStab C) \
            (s ∩ a • (mulStab C) * (mulStab (s ∩ a • (mulStab C) * (t ∩ b • (mulStab C)))))) := by
      rw [card_sdiff_of_subset
          (subset_trans (mul_subset_mul_left hst)
            (subset_trans (mul_subset_mul_right inter_subset_right) _)),
        card_smul_finset, Int.ofNat_sub]
      · apply le_trans (card_le_card (mul_subset_mul_left hst))
        apply
          le_trans (card_le_card inter_mul_subset)
            (le_of_le_of_eq (card_le_card inter_subset_right) _)
        rw [smul_mul_assoc, mulStab_mul_mulStab, card_smul_finset]
      · simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * (mulStab C)) -
          #((s ∪ t) * (mulStab (s ∩ a • (mulStab C) * (t ∩ b • (mulStab C))))) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      gcongr #?_
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • (mulStab C) := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      replace hyst : y ∈ s := by
        apply or_iff_not_imp_right.mp (mem_union.mp hyst)
        contrapose hsC
        exact not_disjoint_iff.mpr ⟨y, hsC, hyC⟩
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd

@[to_additive]
lemma inter_mul_sub_card_le {a : α} {s t C : Finset α} (has : a ∈ s)
    (hst : (mulStab (s ∩ a • (mulStab C) * (t ∩ a • (mulStab C)))) ⊆ (mulStab C)) :
    (#(mulStab C) : ℤ) -
          #(s ∩ a • (mulStab C) * (mulStab (s ∩ a • (mulStab C) * (t ∩ a • (mulStab C))))) -
        #(t ∩ a • (mulStab C) * (mulStab (s ∩ a • (mulStab C) * (t ∩ a • (mulStab C))))) ≤
      #((s ∪ t) * (mulStab C)) -
        #((s ∪ t) * (mulStab (s ∩ a • (mulStab C) * (t ∩ a • (mulStab C))))) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#(mulStab C) : ℤ) -
            #(s ∩ a • (mulStab C) * (mulStab (s ∩ a • (mulStab C) * (t ∩ a • (mulStab C))))) -
          #(t ∩ a • (mulStab C) * (mulStab (s ∩ a • (mulStab C) * (t ∩ a • (mulStab C))))) ≤
        #(a • (mulStab C) \
            ((s ∩ a • (mulStab C) ∪ t ∩ a • (mulStab C)) *
              (mulStab (s ∩ a • (mulStab C) * (t ∩ a • (mulStab C)))))) := by
      rw [card_sdiff_of_subset, Int.ofNat_sub (card_le_card _), card_smul_finset]
      · grw [union_mul, le_sub_iff_add_le, card_union_le]
        norm_num
      all_goals
        apply subset_trans (mul_subset_mul_left hst)
        rw [← union_inter_distrib_right]
        refine subset_trans (mul_subset_mul_right inter_subset_right) ?_
        simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * (mulStab C)) -
          #((s ∪ t) * (mulStab (s ∩ a • (mulStab C) * (t ∩ a • (mulStab C))))) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      apply card_le_card
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      rw [← union_inter_distrib_right]
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • (mulStab C) := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd

set_option linter.dupNamespace false in
@[to_additive]
private lemma card_mul_add_card_lt (hC : C.Nonempty) (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hCst : C ⊆ s * t) (hCst' : Disjoint C (s' * t')) :
    #(s' * t') + #s' < #(s * t) + #s :=
  add_lt_add_of_lt_of_le
      (by
        rw [← tsub_pos_iff_lt, ← card_sdiff_of_subset (mul_subset_mul hs ht), card_pos]
        exact hC.mono (subset_sdiff.2 ⟨hCst, hCst'⟩)) <|
    card_le_card hs

/-! ### Kneser's theorem -/

variable (s t)

/-- **Kneser's multiplication theorem**: A lower bound on the size of `s * t` in terms of its
stabilizer. -/
@[to_additive /-- **Kneser's addition theorem**: A lower bound on the size of `s + t` in terms of
its stabilizer. -/]
theorem mul_kneser :
    #(s * (mulStab (s * t))) + #(t * (mulStab (s * t)))
      ≤ #(s * t) + #(mulStab (s * t)) := by
  -- We're doing induction on `#(s * t) + #s` generalizing the group. This is a bit tricky
  -- in Lean.
  set n : ℕ := #(s * t) + #s with hn
  clear_value n
  induction n using Nat.strong_induction_on generalizing α with | ind n ih =>
  subst hn
  -- The cases `s = ∅` and `t = ∅` are easily taken care of.
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  classical
  -- We distinguish whether `s * t` has trivial stabilizer.
  obtain hstab | hstab := ne_or_eq (mulStab (s * t)) 1
  · have image_coe_mul :
      ((s * t).image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) =
        s.image (↑) * t.image (↑) :=
      image_mul (QuotientGroup.mk' _ : α →* α ⧸ stabilizer α (↑(s * t) : Set α))
    suffices hineq :
      #(mulStab (s * t)) *
          (#(s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) +
              #(t.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) -  1) ≤
        #(s * t) by
    -- now to prove that `#(s * (mulStab (s * t))) = #(mulStab (s * t)) * #(s.image (↑))` and
    -- the analogous statement for `s` and `t` interchanged
    -- this will conclude the proof of the first case immediately
      rw [mul_tsub, mul_one, mul_add, tsub_le_iff_left, card_mulStab_mul_card_image_coe',
        card_mulStab_mul_card_image_coe'] at hineq
      convert! hineq using 1
      exact add_comm _ _
    refine le_of_le_of_eq (mul_le_mul_right ?_ _) (card_mul_card_eq_mulStab_card_mul_coe s t).symm
    have := ih _ ?_ (s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) (t.image (↑)) rfl
    · classical
      simpa only [← image_coe_mul, mulStab_image_coe_quotient (hs.mul ht), mul_one,
        tsub_le_iff_right, card_one] using this
    rw [← image_coe_mul, card_mul_card_eq_mulStab_card_mul_coe]
    exact
      add_lt_add_of_lt_of_le
        (lt_mul_left ((hs.mul ht).image _).card_pos <|
          Finset.one_lt_card.2 ((nonempty_mulStab_nontrivial (hs.mul ht)).2 hstab))
        card_image_le
  -- Simplify the induction hypothesis a bit. We will only need it over `α` from now on.
  simp only [hstab, mul_one, card_one] at ih ⊢
  replace ih := fun s' t' h => @ih _ h α _ _ s' t' rfl
  obtain ⟨a, rfl⟩ | ⟨a, ha, b, hb, hab⟩ := hs.exists_eq_singleton_or_nontrivial
  · rw [card_singleton, card_singleton_mul, add_comm]
  have : b / a ∉ (mulStab t) := by
    refine fun h => hab (Eq.symm (eq_of_div_eq_one ?_))
    replace h := subset_mulStab_mul_right hs h
    rw [hstab, mem_one] at h
    exact h
  simp only [mem_mulStab' ht, smul_eq_mul, Classical.not_forall, exists_prop] at this
  obtain ⟨c, hc, hbac⟩ := this
  set t' := (a / c) • t with ht'
  clear_value t'
  rw [← inv_smul_eq_iff] at ht'
  subst ht'
  rename' t' => t
  rw [mem_inv_smul_finset_iff, smul_eq_mul, div_mul_cancel] at hc
  rw [div_mul_comm, mem_inv_smul_finset_iff, smul_eq_mul, ← mul_assoc, div_mul_div_cancel',
    div_self', one_mul] at hbac
  rw [smul_finset_nonempty] at ht
  simp only [mul_smul_comm, mulStab_smul, card_smul_finset] at *
  have hst : (s ∩ t).Nonempty := ⟨_, mem_inter.2 ⟨ha, hc⟩⟩
  have hsts : s ∩ t ⊂ s :=
    ⟨inter_subset_left, not_subset.2 ⟨_, hb, fun h => hbac <| inter_subset_right h⟩⟩
  clear! a b
  set convergent : Set (Finset α) :=
    {C | C ⊆ s * t ∧ #(s ∩ t) + #((s ∪ t) * (mulStab C)) ≤ #C + #(mulStab C)}
  have convergent_nonempty : convergent.Nonempty := by
    refine ⟨s ∩ t * (s ∪ t), inter_mul_union_subset, (add_le_add_left (card_le_card <|
      subset_mul_left _ <| one_mem_mulStab.2 <| hst.mul <| hs.mono subset_union_left) _).trans <|
        ih (s ∩ t) (s ∪ t) ?_⟩
    exact add_lt_add_of_le_of_lt (card_le_card inter_mul_union_subset) (card_lt_card hsts)
  let C := argminOn (fun C : Finset α => #(mulStab C)) _ convergent_nonempty
  set H := (mulStab C) with hH
  obtain ⟨hCst, hCcard⟩ : C ∈ convergent := argminOn_mem _ _ _
  have hCmin (D : Finset α) (hDH : (mulStab D) ⊂ H) : D ∉ convergent := fun hD ↦
    (card_lt_card hDH).not_ge <| argminOn_le (fun D : Finset α => #(mulStab D)) _ hD
  clear_value C
  clear convergent_nonempty
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp [hst.ne_empty] at hCcard
  -- If the stabilizer of `C` is trivial, then
  -- `#s + #t - 1 = #(s ∩ t) + #(s ∪ t) - 1 = ≤ #C ≤ #(s * t)`
  obtain hCstab | hCstab := eq_singleton_or_nontrivial (one_mem_mulStab.2 hC)
  · simp only [hCstab, card_singleton, card_mul_singleton, card_inter_add_card_union] at hCcard
    grw [hCcard, hCst]
  exfalso
  have : ¬s * t * H ⊆ s * t := by
    rw [mul_subset_left_iff (hs.mul ht), hstab, ← coe_subset, coe_one]
    exact hCstab.coe.not_subset_singleton
  simp_rw [mul_subset_iff_left, Classical.not_forall, mem_mul] at this
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ := this
  set s₁ := s ∩ a • H with hs₁
  set s₂ := s ∩ b • H with hs₂
  set t₁ := t ∩ b • H with ht₁
  set t₂ := t ∩ a • H with ht₂
  have hs₁s : s₁ ⊆ s := inter_subset_left
  have hs₂s : s₂ ⊆ s := inter_subset_left
  have ht₁t : t₁ ⊆ t := inter_subset_left
  have ht₂t : t₂ ⊆ t := inter_subset_left
  have has₁ : a ∈ s₁ := mem_inter.mpr ⟨ha, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hbt₁ : b ∈ t₁ := mem_inter.mpr ⟨hb, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hs₁ne : s₁.Nonempty := ⟨_, has₁⟩
  have ht₁ne : t₁.Nonempty := ⟨_, hbt₁⟩
  set C₁ := C ∪ s₁ * t₁
  set C₂ := C ∪ s₂ * t₂
  set H₁ := (mulStab (s₁ * t₁)) with hH₁
  set H₂ := (mulStab (s₂ * t₂))
  have hC₁st : C₁ ⊆ s * t := union_subset hCst (mul_subset_mul hs₁s ht₁t)
  have hC₂st : C₂ ⊆ s * t := union_subset hCst (mul_subset_mul hs₂s ht₂t)
  have hstabH₁ : s₁ * t₁ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hstabH₂ : s₂ * t₂ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm, mul_comm s₂ t₂]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hCst₁ := disjoint_of_subset_right hstabH₁ (disjoint_smul_mulStab hCst hab)
  have hCst₂ := disjoint_of_subset_right hstabH₂ (disjoint_smul_mulStab hCst hab)
  have hst₁ : #(s₁ * t₁) + #s₁ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₁s ht₁t hCst hCst₁
  have hst₂ : #(s₂ * t₂) + #s₂ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₂s ht₂t hCst hCst₂
  have hC₁stab : (mulStab C₁) = H₁ := mulStab_union hs₁ne ht₁ne hab hCst₁
  have hH₁H : H₁ ⊂ H := mulStab_mul_ssubset_mulStab hs₁ne ht₁ne hab
  have aux1₁ :=
    mul_aux1 (ih _ _ hst₁) hCcard
      (not_le.1 fun h => hCmin _ (hC₁stab.trans_ssubset hH₁H) ⟨hC₁st, h⟩) hC₁stab hCst₁
  obtain ht₂ | ht₂ne := t₂.eq_empty_or_nonempty
  · have aux₁_contr :=
      disjoint_mul_sub_card_le b (hs₁s has₁) (disjoint_iff_inter_eq_empty.2 ht₂) hH₁H.subset
    linarith [aux1₁, aux₁_contr, Int.natCast_nonneg #(t₁ * (mulStab (s₁ * t₁)))]
  obtain hs₂ | hs₂ne := s₂.eq_empty_or_nonempty
  · have aux1₁_contr :
      (#(mulStab C) : ℤ) - #(t₁ * (mulStab (s₁ * t₁))) ≤
        #((s ∪ t) * (mulStab C)) - #((s ∪ t) * (mulStab (s₁ * t₁))) := by
      simpa [union_comm, mul_comm s₁ t₁] using
        disjoint_mul_sub_card_le a (ht₁t hbt₁) (disjoint_iff_inter_eq_empty.2 hs₂)
          (by rw [mul_comm]; exact hH₁H.subset)
    linarith [aux1₁, aux1₁_contr, Int.natCast_nonneg #(s₁ * (mulStab (s₁ * t₁)))]
  have hC₂stab : (mulStab C₂) = H₂ := mulStab_union hs₂ne ht₂ne (by rwa [mul_comm]) hCst₂
  have hH₂H : H₂ ⊂ H := mulStab_mul_ssubset_mulStab hs₂ne ht₂ne (by rwa [mul_comm])
  have aux1₂ :=
    mul_aux1 (ih _ _ hst₂) hCcard
      (not_le.1 fun h => hCmin _ (hC₂stab.trans_ssubset hH₂H) ⟨hC₂st, h⟩) hC₂stab hCst₂
  obtain habH | habH := eq_or_ne (a • H) (b • H)
  · rw [hH₁, hs₁, ht₁, ← habH, hH] at hH₁H
    refine aux1₁.not_ge ?_
    simp only [hs₁, ht₁, ← habH, inter_mul_sub_card_le (hs₁s has₁) hH₁H.subset, H]
  -- temporarily skipping deduction of inequality (2)
  set S := a • H \ (s₁ ∪ t₂) with hS
  set T := b • H \ (s₂ ∪ t₁) with hT
  have hST : Disjoint S T :=
    ((pairwiseDisjoint_smul_finset_mulStab C) (Set.mem_range_self _) (Set.mem_range_self _)
          habH).mono
      sdiff_le sdiff_le
  have hSst : S ⊆ a • H \ (s ∪ t) := by
    simp only [hS, hs₁, ht₂, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hTst : T ⊆ b • H \ (s ∪ t) := by
    simp only [hT, hs₂, ht₁, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hSTst : Disjoint (S ∪ T) (s ∪ t) := (subset_sdiff.1 hSst).2.sup_left (subset_sdiff.1 hTst).2
  have hstconv : s * t ∉ convergent := by
    apply hCmin (s * t)
    rw [hstab]
    refine ((nonempty_mulStab_nontrivial hC).mp hCstab).symm.ssubset_of_subset ?_
    simp only [one_subset, one_mem_mulStab, hC]
  simp only [Set.mem_ofPred_eq, Subset.rfl, true_and, not_le, hstab, mul_one, card_one,
    convergent] at hstconv
  zify at hstconv
  have hSTcard : (#S : ℤ) + #T + #(s ∪ t) ≤ #((s ∪ t) * H) := by
    norm_cast
    conv_lhs => rw [← card_union_of_disjoint hST, ← card_union_of_disjoint hSTst, ← mul_one (s ∪ t)]
    refine card_le_card
      (union_subset (union_subset ?_ ?_) <| mul_subset_mul_left <| one_subset.2 (nonempty_one_mem_mulStab hC))
    · exact hSst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_left _ ha)
    · exact hTst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_right _ hb)
  have hH₁ne : H₁.Nonempty := (nonempty_mulStab (hs₁ne.mul ht₁ne))
  have hH₂ne : H₂.Nonempty := (nonempty_mulStab (hs₂ne.mul ht₂ne))
  -- Now we prove inequality (2)
  have aux2₁ : (#s₁ : ℤ) + #t₁ + #H₁ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₁H.subset).trans_lt aux1₁) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₁ne.mul ht₁ne) hH₁H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    gcongr _ - (Nat.cast ?_ + Nat.cast ?_) <;> exact card_le_card_mul_right hH₁ne
  have aux2₂ : (#s₂ : ℤ) + #t₂ + #H₂ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₂H.subset).trans_lt aux1₂) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₂ne.mul ht₂ne) hH₂H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    exact sub_le_sub_left (add_le_add (Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) <|
      Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) _
  -- Now we deduce inequality (3) using the above lemma in addition to the facts that `s * t` is not
  -- convergent and then induction hypothesis applied to `sᵢ` and `tᵢ`
  have aux3₁ : (#S : ℤ) + #T + #s₁ + #t₁ - #H₁ < #H :=
    calc
      (#S : ℤ) + #T + #s₁ + #t₁ - #H₁
        < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₁ * t₁) := by
        have ih₁ :=
          (add_le_add (card_le_card_mul_right hH₁ne) <| card_le_card_mul_right hH₁ne).trans
            (ih _ _ hst₁)
        zify at ih₁
        linarith [hstconv, ih₁]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₁ * t₁) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₁] using card_le_card hC₁st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux3₂ : (#S : ℤ) + #T + #s₂ + #t₂ - #H₂ < #H :=
    calc
      (#S : ℤ) + #T + #s₂ + #t₂ - #H₂
       < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₂ * t₂) := by
        have ih₂ :=
          (add_le_add (card_le_card_mul_right hH₂ne) <| card_le_card_mul_right hH₂ne).trans
            (ih _ _ hst₂)
        zify at hstconv ih₂
        linarith [ih₂]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₂ * t₂) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₂] using card_le_card hC₂st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux4₁ : #H ≤ #S + (#s₁ + #t₂) := by
    grw [← card_smul_finset a H, card_le_card_sdiff_add_card, card_union_le]
  have aux4₂ : #H ≤ #T + (#s₂ + #t₁) := by
    grw [← card_smul_finset b H, card_le_card_sdiff_add_card, card_union_le]
  linarith [aux2₁, aux2₂, aux3₁, aux3₂, aux4₁, aux4₂]

/-- The strict version of **Kneser's multiplication theorem**. If the LHS of `Finset.mul_kneser`
does not equal the RHS, then it is in fact much smaller. -/
@[to_additive /-- The strict version of **Kneser's addition theorem**. If the LHS of
`Finset.add_kneser` does not equal the RHS, then it is in fact much smaller. -/]
lemma mul_strict_kneser (h : #(s * (mulStab (s * t))) + #(t * (mulStab (s * t))) <
      #(s * t) + #(mulStab (s * t))) :
    #(s * (mulStab (s * t))) + #(t * (mulStab (s * t))) ≤ #(s * t) :=
  Nat.le_of_lt_add_of_dvd h
      ((card_mulStab_dvd_card_mul_mulStab _ _).add <| card_mulStab_dvd_card_mul_mulStab _ _) <|
    card_mulStab_dvd_card _

end FreimanKneser


namespace SharpBounds

open scoped Pointwise

private theorem cast_sumset (A : Finset ℤ) (m : ℕ) :
    (A + A).image (fun x : ℤ => (x : ZMod m)) =
      A.image (fun x : ℤ => (x : ZMod m)) + A.image (fun x : ℤ => (x : ZMod m)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩, (Int.cast_add a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, Int.cast_add a b⟩

private theorem cast_sumset_erase (A : Finset ℤ) (m : ℕ) (hm : 0 < m)
    (h0 : (0 : ℤ) ∈ A) (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ m) :
    (A + A).image (fun a : ℤ => (a : ZMod m)) ⊆
      ((A + A) \ A.image (fun a => (m : ℤ) + a)).image (fun a : ℤ => (a : ZMod m)) := by
  let D := A.image (fun a => (m : ℤ) + a)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  by_cases hxD : x ∈ D
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxD
    have h0D : (0 : ℤ) ∉ D := by
      rintro hbad
      obtain ⟨b, hb, hb0⟩ := Finset.mem_image.mp hbad
      have hn := (hA b hb).1
      omega
    by_cases haM : a = (m : ℤ)
    · refine Finset.mem_image.mpr ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_add.mpr ⟨0, h0, 0, h0, by simp⟩, h0D⟩, ?_⟩
      simp [haM, Int.cast_add]
    · have haD : a ∉ D := by
        rintro hbad
        obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hbad
        have hle := (hA a ha).2
        have hn := (hA b hb).1
        omega
      refine Finset.mem_image.mpr
        ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_add.mpr ⟨0, h0, a, ha, by simp⟩, haD⟩, ?_⟩
      simp [Int.cast_add]
  · exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxD⟩, rfl⟩

/-- The upper-endpoint translate contributes one extra lift for each point of A. -/
theorem sumset_card_ge_modular_add_card (A : Finset ℤ) (m : ℕ) (hm : 0 < m)
    (h0 : (0 : ℤ) ∈ A) (hM : (m : ℤ) ∈ A)
    (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ m) :
    ((A + A).image (fun a : ℤ => (a : ZMod m))).card + A.card ≤ (A + A).card := by
  let D := A.image (fun a => (m : ℤ) + a)
  have hD : D ⊆ A + A := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_add.mpr ⟨m, hM, a, ha, rfl⟩
  have hcard : D.card = A.card := Finset.card_image_of_injOn (fun _ _ _ _ h => add_left_cancel h)
  have hmod : ((A + A).image (fun a : ℤ => (a : ZMod m))) ⊆
      (((A + A) \ D).image (fun a : ℤ => (a : ZMod m))) := by
    exact cast_sumset_erase A m hm h0 hA
  have hle := (Finset.card_le_card hmod).trans Finset.card_image_le
  have hc := Finset.card_sdiff_add_card_eq_card hD
  omega

private theorem mod_card (A : Finset ℤ) (m : ℕ) (hm : 0 < m)
    (h0 : (0 : ℤ) ∈ A) (hM : (m : ℤ) ∈ A)
    (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ m) :
    (A.image (fun a : ℤ => (a : ZMod m))).card = A.card - 1 := by
  have him : A.image (fun a : ℤ => (a : ZMod m)) =
      (A.erase (m : ℤ)).image (fun a : ℤ => (a : ZMod m)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨a, ha, rfl⟩
      by_cases h : a = (m : ℤ)
      · exact ⟨0, ⟨by omega, h0⟩, by simp [h]⟩
      · exact ⟨a, ⟨h, ha⟩, rfl⟩
    · rintro ⟨a, ⟨_, ha⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
  rw [him, Finset.card_image_of_injOn, Finset.card_erase_of_mem hM]
  intro a ha b hb hab
  have ha' := Finset.mem_erase.mp ha
  have hb' := Finset.mem_erase.mp hb
  obtain ⟨ha₀, haₘ⟩ := hA a ha'.2
  obtain ⟨hb₀, hbₘ⟩ := hA b hb'.2
  have haLt : a < m := lt_of_le_of_ne haₘ ha'.1
  have hbLt : b < m := lt_of_le_of_ne hbₘ hb'.1
  have heq := (ZMod.intCast_eq_intCast_iff' a b m).mp hab
  rwa [Int.emod_eq_of_lt ha₀ haLt, Int.emod_eq_of_lt hb₀ hbLt] at heq

/-- The surplus contributed by integer sums in a modular set disjoint from the endpoint lifts. -/
private theorem extra_lifts (A J : Finset ℤ) (F : Finset (ZMod m)) (hm : 0 < m)
    (h0 : (0 : ℤ) ∈ A) (hM : (m : ℤ) ∈ A)
    (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ m) (hJ : J ⊆ A + A)
    (hJF : ∀ x ∈ J, (x : ZMod m) ∈ F) (hFA : Disjoint F (A.image (fun x : ℤ => (x : ZMod m))))
    (hFS : F ⊆ (A + A).image (fun x : ℤ => (x : ZMod m))) :
    ((A + A).image (fun x : ℤ => (x : ZMod m))).card + A.card + J.card ≤
      (A + A).card + F.card := by
  let D := A.image (fun a => (m : ℤ) + a)
  let R := (A + A) \ D
  let T := R.filter (fun x : ℤ => (x : ZMod m) ∉ F)
  let C := (A + A).image (fun x : ℤ => (x : ZMod m))
  have hD : D ⊆ A + A := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_add.mpr ⟨m, hM, a, ha, rfl⟩
  have hcardD : D.card = A.card :=
    Finset.card_image_of_injOn (fun _ _ _ _ h => add_left_cancel h)
  have hmod : C ⊆ R.image (fun a : ℤ => (a : ZMod m)) := cast_sumset_erase A m hm h0 hA
  have hT : C \ F ⊆ T.image (fun x : ℤ => (x : ZMod m)) := by
    intro y hy
    obtain ⟨hyC, hyF⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hmod hyC)
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hyF⟩, rfl⟩
  have hJT : J ⊆ R \ T := by
    intro x hx
    have hxF := hJF x hx
    have hxD : x ∉ D := by
      rintro hbad
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbad
      apply Finset.disjoint_left.mp hFA hxF
      exact Finset.mem_image.mpr ⟨a, ha, by simp [Int.cast_add]⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hJ hx, hxD⟩,
      fun hz => (Finset.mem_filter.mp hz).2 hxF⟩
  have hTle := (Finset.card_le_card hT).trans Finset.card_image_le
  have hJle := Finset.card_le_card hJT
  have hdel : R.card + D.card = (A + A).card := Finset.card_sdiff_add_card_eq_card hD
  have hrest : (R \ T).card + T.card = R.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  rw [hcardD] at hdel
  have hCF : (C \ F).card + F.card = C.card := Finset.card_sdiff_add_card_eq_card hFS
  change C.card + A.card + J.card ≤ (A + A).card + F.card
  omega

private def coset (H : Finset (ZMod m)) (a : ZMod m) : Finset (ZMod m) :=
  H.image (fun h => a + h)

private theorem coset_mem {H : Finset (ZMod m)} {a x : ZMod m} :
    x ∈ coset H a ↔ ∃ h ∈ H, a + h = x := Finset.mem_image

private theorem coset_card (H : Finset (ZMod m)) (a : ZMod m) :
    (coset H a).card = H.card :=
  Finset.card_image_of_injOn (fun _ _ _ _ h => add_left_cancel h)

private theorem coset_count {A : Finset ℤ} {H B : Finset (ZMod m)}
    (hB : B = A.image (fun x : ℤ => (x : ZMod m))) (hBH : B ⊆ B + H)
    {a : ZMod m} (ha : a ∈ B) :
    B.card + H.card ≤ (B + H).card +
      (A.filter (fun x : ℤ => (x : ZMod m) ∈ coset H a)).card := by
  let D := coset H a
  let K := A.filter (fun x : ℤ => (x : ZMod m) ∈ D)
  have hD : D ⊆ B + H := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := coset_mem.mp hz
    exact Finset.mem_add.mpr ⟨a, ha, y, hy, rfl⟩
  have hI : B ∩ D ⊆ K.image (fun x : ℤ => (x : ZMod m)) := by
    intro z hz
    obtain ⟨hzB, hzD⟩ := Finset.mem_inter.mp hz
    rw [hB] at hzB
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzB
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hzD⟩, rfl⟩
  have hu := Finset.card_le_card (Finset.union_subset hBH hD)
  have hi := (Finset.card_le_card hI).trans Finset.card_image_le
  have hc := Finset.card_union_add_card_inter B D
  have hd := coset_card H a
  change D.card = H.card at hd
  change B.card + H.card ≤ (B + H).card + K.card
  omega

/- Reuses the accepted CrowdSharp lemma-1d-ordered-sumset-lower-bound proof. -/
private theorem ordered_sumset_lower (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card - 1 ≤ (A + B).card := by
  let a := A.min' hA
  let b := B.max' hB
  let F := B.image (fun x => a + x)
  let G := (A.erase a).image (fun x => x + b)
  have ha : a ∈ A := Finset.min'_mem _ _
  have hb : b ∈ B := Finset.max'_mem _ _
  have hF : F.card = B.card := Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  have hG : G.card = A.card - 1 := (Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)).trans
    (Finset.card_erase_of_mem ha)
  have hdisj : Disjoint F G := by
    refine Finset.disjoint_left.mpr ?_
    intro z hzF hzG
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hzF
    obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp hzG
    have hyne : y ≠ a := (Finset.mem_erase.mp hy).1
    have hay : a < y := lt_of_le_of_ne (A.min'_le y (Finset.mem_erase.mp hy).2) hyne.symm
    have hxb : x ≤ b := B.le_max' x hx
    omega
  have hsub : F ∪ G ⊆ A + B := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
      exact Finset.mem_add.mpr ⟨a, ha, x, hx, he⟩
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
      exact Finset.mem_add.mpr ⟨x, (Finset.mem_erase.mp hx).2, b, hb, he⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hF, hG] at hc
  have hA₀ := Finset.card_pos.mpr hA
  omega

/-- The composite-modulus argument after isolating the Kneser and generation inputs. -/
theorem diameter_of_kneser (A : Finset ℤ) (m : ℕ) [NeZero m] (hm : 0 < m)
    (h0 : (0 : ℤ) ∈ A) (hM : (m : ℤ) ∈ A)
    (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ m) (hk : 3 ≤ A.card)
    (hd : (A + A).card ≤ 3 * A.card - 4)
    (H : Finset (ZMod m)) (hH0 : 0 ∈ H)
    (hHadd : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H)
    (hHneg : ∀ a ∈ H, -a ∈ H)
    (B : Finset (ZMod m)) (hB : B = A.image (fun x : ℤ => (x : ZMod m)))
    (hstab : B + B + H = B + B)
    (hkn : 2 * (B + H).card ≤ (B + B).card + H.card)
    (hgen : B ⊆ H → H = Finset.univ) :
    m + A.card ≤ (A + A).card := by
  let C := B + B
  have hC : C = (A + A).image (fun x : ℤ => (x : ZMod m)) := by
    simp only [C, hB, cast_sumset]
  by_cases hfull : C = Finset.univ
  · have hc : C.card = m := by rw [hfull, Finset.card_univ, ZMod.card]
    have hs := sumset_card_ge_modular_add_card A m hm h0 hM hA
    rwa [← hC, hc] at hs
  have hB0 : 0 ∈ B := by rw [hB]; exact Finset.mem_image.mpr ⟨0, h0, by simp⟩
  have hBH : B ⊆ B + H := fun b hb => Finset.mem_add.mpr ⟨b, hb, 0, hH0, add_zero _⟩
  have hBC : B ⊆ C := fun b hb => Finset.mem_add.mpr ⟨b, hb, 0, hB0, add_zero _⟩
  have hHC : B + H ⊆ C := by
    change B + H ⊆ B + B
    rw [← hstab]
    exact Finset.add_subset_add_right hBC
  have hsub : H ⊆ B + H := fun a ha => Finset.mem_add.mpr ⟨0, hB0, a, ha, zero_add _⟩
  have hstrict : H.card < (B + H).card := by
    by_contra! hn
    have hEq := Finset.eq_of_subset_of_card_le hsub hn
    have hbH : B ⊆ H := hBH.trans (by rw [← hEq])
    have heq := hgen hbH
    exact hfull (Finset.Subset.antisymm (Finset.subset_univ _) (heq ▸ hsub.trans hHC))
  have hClt : (B + H).card < C.card := by change 2 * (B + H).card ≤ C.card + H.card at hkn; omega
  obtain ⟨z, hz, hzBH⟩ := Finset.exists_mem_notMem_of_card_lt_card hClt
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
  let F := coset H (a + b)
  have hFC : F ⊆ C := by
    intro y hy
    obtain ⟨h, hh, rfl⟩ := coset_mem.mp hy
    change a + b + h ∈ B + B
    rw [← hstab]
    exact Finset.mem_add.mpr ⟨a + b, Finset.mem_add.mpr ⟨a, ha, b, hb, rfl⟩, h, hh, rfl⟩
  have hFB : Disjoint F B := by
    apply Finset.disjoint_left.mpr
    intro y hy hyB
    obtain ⟨h, hh, rfl⟩ := coset_mem.mp hy
    exact hzBH (Finset.mem_add.mpr ⟨a + b + h, hyB, -h, hHneg h hh, by abel⟩)
  let K := A.filter (fun x : ℤ => (x : ZMod m) ∈ coset H a)
  let L := A.filter (fun x : ℤ => (x : ZMod m) ∈ coset H b)
  have hn (x : ZMod m) (hx : x ∈ B) :
      (A.filter (fun y : ℤ => (y : ZMod m) ∈ coset H x)).Nonempty := by
    rw [hB] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, coset_mem.mpr ⟨0, hH0, add_zero _⟩⟩⟩
  have hK : K.Nonempty := hn a ha
  have hL : L.Nonempty := hn b hb
  have hJ : K + L ⊆ A + A :=
    Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hJF : ∀ x ∈ K + L, (x : ZMod m) ∈ F := by
    intro x hx
    obtain ⟨y, hy, w, hw, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨s, hs, hs'⟩ := coset_mem.mp (Finset.mem_filter.mp hy).2
    obtain ⟨t, ht, ht'⟩ := coset_mem.mp (Finset.mem_filter.mp hw).2
    exact coset_mem.mpr ⟨s + t, hHadd s hs t ht, by rw [Int.cast_add, ← hs', ← ht']; abel⟩
  have hLift := extra_lifts A (K + L) F hm h0 hM hA hJ hJF (by rwa [← hB]) (by rwa [← hC])
  have hcd := ordered_sumset_lower K L hK hL
  have hKa : B.card + H.card ≤ (B + H).card + K.card := coset_count hB hBH ha
  have hLb : B.card + H.card ≤ (B + H).card + L.card := coset_count hB hBH hb
  have hF : F.card = H.card := coset_card H _
  have hcardB : B.card = A.card - 1 := hB ▸ mod_card A m hm h0 hM hA
  change 2 * (B + H).card ≤ C.card + H.card at hkn
  rw [← hC, hF] at hLift
  omega



private theorem gcd_cast_mem {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (f : ι → ℕ) (H : AddSubgroup (ZMod m)) (hf : ∀ x ∈ A, (f x : ZMod m) ∈ H) :
    ((A.gcd f : ℕ) : ZMod m) ∈ H := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have hx := hf a (Finset.mem_insert_self _ _)
    have hy := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.gcd_insert]
    change (Nat.gcd (f a) (A.gcd f) : ZMod m) ∈ H
    have hz := congrArg (fun z : ℤ => (z : ZMod m)) (Nat.gcd_eq_gcd_ab (f a) (A.gcd f))
    push_cast at hz
    rw [hz]
    simpa only [zsmul_eq_mul, mul_comm] using
      H.add_mem (H.zsmul_mem hx (Nat.gcdA (f a) (A.gcd f)))
        (H.zsmul_mem hy (Nat.gcdB (f a) (A.gcd f)))

private theorem mod_generator (A : Finset ℤ) (m : ℕ) [NeZero m]
    (hA : ∀ a ∈ A, 0 ≤ a) (hg : A.gcd Int.toNat = 1) (H : AddSubgroup (ZMod m))
    (hsub : ∀ x ∈ A, (x : ZMod m) ∈ H) : H = ⊤ := by
  have h1 := gcd_cast_mem A Int.toNat H (fun x hx => by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hA x hx)]; exact hsub x hx)
  rw [hg, Nat.cast_one] at h1
  refine top_unique (fun x _ => ?_)
  have hx := H.zsmul_mem h1 (ZMod.cast x : ℤ)
  simpa only [zsmul_eq_mul, mul_one, ZMod.intCast_zmod_cast] using hx

private theorem affine_sum_card (A B : Finset ℤ) (a d : ℤ) (hd : d ≠ 0)
    (hA : B.image (fun x => a + x * d) = A) :
    A.card = B.card ∧ (A + A).card = (B + B).card := by
  have inj (b : ℤ) : Function.Injective (fun x : ℤ => b + x * d) := by
    intro x y he
    exact mul_right_cancel₀ hd (add_left_cancel he)
  have hS : (B + B).image (fun x => (a + a) + x * d) = A + A := by
    rw [← hA]
    ext z
    simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by rw [add_mul]; abel⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by rw [add_mul]; abel⟩
  exact ⟨hA ▸ Finset.card_image_of_injOn (inj a).injOn,
    hS ▸ Finset.card_image_of_injOn (inj (a + a)).injOn⟩

/-- The locked theorem follows from the diameter bound for content-one sets. -/
theorem of_normalized_diameter
    (hNorm : ∀ (B : Finset ℤ) (m : ℕ), 0 < m →
      (0 : ℤ) ∈ B → (m : ℤ) ∈ B → (∀ b ∈ B, 0 ≤ b ∧ b ≤ m) →
      B.gcd Int.toNat = 1 → 3 ≤ B.card → (B + B).card ≤ 3 * B.card - 4 →
      m + B.card ≤ (B + B).card) :
    target_conjecture := by
  intro A hk
  let S := A + A
  change S.card ≤ 3 * A.card - 4 → _
  intro hd
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let a := A.min' hne
  have ha : a ∈ A := Finset.min'_mem _ _
  have hmin (x : ℤ) (hx : x ∈ A) : a ≤ x := Finset.min'_le _ _ hx
  let f (x : ℤ) := (x - a).toNat
  let d := A.gcd f
  have hd0 : d ≠ 0 := by
    intro h
    have hall := Finset.gcd_eq_zero_iff.mp h
    have hsub : A ⊆ {a} := by
      intro x hx
      have hfx := hall x hx
      have hxa := hmin x hx
      simp only [Finset.mem_singleton]
      change (x - a).toNat = 0 at hfx
      omega
    have hc := Finset.card_le_card hsub
    simp at hc
    omega
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
  obtain ⟨g, hg, hgcd⟩ := Finset.extract_gcd f hne
  let B := A.image (fun x => (g x : ℤ))
  have hg0 : g a = 0 := by
    have h := hg a ha
    change (a - a).toNat = d * g a at h
    simpa [hd0] using h.symm
  have h0 : (0 : ℤ) ∈ B := Finset.mem_image.mpr ⟨a, ha, by simp [hg0]⟩
  have hBn : B.Nonempty := ⟨0, h0⟩
  have hB₀ (x : ℤ) (hx : x ∈ B) : 0 ≤ x := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact Int.natCast_nonneg _
  let m := (B.max' hBn).toNat
  have hmax : B.max' hBn ∈ B := Finset.max'_mem _ _
  have hm_eq : (m : ℤ) = B.max' hBn := Int.toNat_of_nonneg (hB₀ _ hmax)
  have hm : (m : ℤ) ∈ B := hm_eq ▸ hmax
  have hB (x : ℤ) (hx : x ∈ B) : 0 ≤ x ∧ x ≤ m :=
    ⟨hB₀ x hx, hm_eq ▸ Finset.le_max' _ _ hx⟩
  have hcardg : B.gcd Int.toNat = 1 := by
    unfold B
    rw [Finset.gcd_image]
    exact (Finset.gcd_congr rfl (fun x _ => Int.toNat_natCast (g x))).trans hgcd
  have rec_eq (x : ℤ) (hx : x ∈ A) : a + (g x : ℤ) * (d : ℤ) = x := by
    have hh := congrArg (fun n : ℕ => (n : ℤ)) (hg x hx)
    change ((x - a).toNat : ℤ) = ((d * g x : ℕ) : ℤ) at hh
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hmin x hx)), Nat.cast_mul] at hh
    rw [mul_comm, ← hh]
    omega
  have hAr : B.image (fun x => a + x * (d : ℤ)) = A := by
    ext x
    simp only [B, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [rec_eq y hy]
    · intro hx
      exact ⟨g x, ⟨x, hx, rfl⟩, rec_eq x hx⟩
  obtain ⟨hc, hs⟩ := affine_sum_card A B a (d : ℤ) (by exact_mod_cast hd0) hAr
  rw [hc] at hk
  have hmpos : 0 < m := by
    by_contra! hbad
    have hsub : B ⊆ {(0 : ℤ)} := by
      intro x hx
      have hb := hB x hx
      simp only [Finset.mem_singleton]
      omega
    have hl := Finset.card_le_card hsub
    simp at hl
    omega
  have hdB : (B + B).card ≤ 3 * B.card - 4 := by
    change (A + A).card ≤ 3 * A.card - 4 at hd
    rwa [hc, hs] at hd
  have hdiam := hNorm B m hmpos h0 hm hB hcardg hk hdB
  refine ⟨a, d, m + 1, hdpos, ?_, ?_⟩
  · change m + 1 ≤ (A + A).card - A.card + 1
    rw [hc, hs]
    omega
  · intro x hx
    have hgb : (g x : ℤ) ∈ B := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hgx := (hB (g x) hgb).2
    exact ⟨g x, by omega, (rec_eq x hx).symm⟩



/- The modular coset counting argument follows the proof of the Lev–Smeliansky
   bound presented in Small Sumset and Diameter, section 1.3, at
   https://upcommons.upc.edu/server/api/core/bitstreams/ea8aa53d-1796-41d9-84fa-13526e52ce1e/content
   (the proof there credits Ruzsa). -/

theorem target_theorem : target_conjecture := by
  apply of_normalized_diameter
  intro A m hm h0 hM hA hg hk hd
  let _ : NeZero m := ⟨by omega⟩
  let B := A.image (fun x : ℤ => (x : ZMod m))
  let H := FreimanKneser.addStab (B + B)
  let K := AddAction.stabilizer (ZMod m) ((B + B : Finset (ZMod m)) : Set (ZMod m))
  have hBn : B.Nonempty := ⟨0, Finset.mem_image.mpr ⟨0, h0, by simp⟩⟩
  have hHK : (H : Set (ZMod m)) = K := FreimanKneser.coe_addStab (hBn.add hBn)
  have hMem (x : ZMod m) : x ∈ H ↔ x ∈ K := by
    change x ∈ (H : Set (ZMod m)) ↔ x ∈ (K : Set (ZMod m))
    rw [hHK]
  refine diameter_of_kneser A m hm h0 hM hA hk hd H ((hMem 0).2 K.zero_mem) ?_ ?_ B rfl ?_ ?_ ?_
  · intro a ha b hb
    exact (hMem (a + b)).2 (K.add_mem ((hMem a).1 ha) ((hMem b).1 hb))
  · intro a ha
    exact (hMem (-a)).2 (K.neg_mem ((hMem a).1 ha))
  · exact FreimanKneser.add_addStab (B + B)
  · simpa only [two_mul] using (FreimanKneser.add_kneser (s := B) (t := B))
  · intro hBH
    have hK : K = ⊤ := mod_generator A m (fun x hx => (hA x hx).1) hg K (fun x hx =>
      (hMem (x : ZMod m)).1 (hBH (Finset.mem_image.mpr ⟨x, hx, rfl⟩)))
    ext x
    simp [hMem x, hK]

#print axioms target_theorem

end SharpBounds


/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
