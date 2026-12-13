import ErdosHypergraphMatchingDag.Specs
import Mathlib.Combinatorics.SetFamily.Compression.UV
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Push
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace ErdosHypergraphMatchingDag.GraphCaseK2ErdosGallaiEliminator

open Finset

/- Compression lemmas adapted to the locked CrowdSharp module from Daniel-Antoniu
Bence-Muk, arXiv:2612.17085v1, Erdos1020R4K3.lean, section 2.
https://arxiv.org/abs/2612.17085
License: CC BY 4.0, https://creativecommons.org/licenses/by/4.0/ .
The extracted lemmas use specific Mathlib imports and are scoped to this module. -/

private def HasMatching {n : ℕ} (F : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  ∃ M : Finset (Finset (Fin n)),
    M ⊆ F ∧ M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id

/-- A hypergraph `F` on `Fin n` is left-shifted if replacing any vertex `j ∈ e` by a smaller
vertex `i ∉ e` keeps the edge in `F`. -/
private def IsLeftShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ (i j : Fin n), i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F

/-- Single-pair left-shift operator `S_{ij}(F)` using Mathlib's `UV.compression`. -/
private def shift {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  UV.compression ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) F

private lemma compress_singleton_eq {n : ℕ} (i j : Fin n) (hij : i ≠ j) (e : Finset (Fin n)) :
    UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) e =
      if j ∈ e ∧ i ∉ e then insert i (e.erase j) else e := by
  unfold UV.compress
  have hcond : (Disjoint ({i} : Finset (Fin n)) e ∧ ({j} : Finset (Fin n)) ≤ e) ↔ (j ∈ e ∧ i ∉ e) := by
    simp [Finset.disjoint_singleton_left, and_comm]
  by_cases h : j ∈ e ∧ i ∉ e
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert,
      Finset.mem_erase, Finset.mem_union]
    by_cases hxi : x = i
    · subst hxi; simp [hij]
    · by_cases hxj : x = j
      · subst hxj; simp [hxi]
      · simp [hxi, hxj]
  · rw [ite_eq_right (fun hc => h (hcond.mp hc)), ite_eq_right h]

private lemma card_shift {n : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n))) :
    (shift i j F).card = F.card := by
  let stay := F.filter (fun e => UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) e ∈ F)
  let move := F.filter (fun e => UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) e ∉ F)
  have hshift_eq : shift i j F = stay ∪ move.image (UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n))) := by
    unfold shift UV.compression
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, move]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hx⟩; exact ⟨a, ⟨ha, hx⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hna⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hna⟩
  have hdisj : Disjoint stay (move.image (UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hx1).1
  rw [hshift_eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn UV.compress_injOn,
      ← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not F _ _),
      Finset.filter_union_filter_not_eq]

private lemma uniform_shift {n r : ℕ} (i j : Fin n) (F : Finset (Finset (Fin n)))
    (hunif : ∀ e ∈ F, e.card = r) : ∀ e ∈ shift i j F, e.card = r := by
  have hsized : (F : Set (Finset (Fin n))).Sized r := fun e he => hunif e he
  have hcard : ({i} : Finset (Fin n)).card = ({j} : Finset (Fin n)).card := by simp
  have h' := hsized.uvCompression hcard
  intro e he
  exact h' he

private lemma no_matching_shift {n k : ℕ} (i j : Fin n) (hij : i ≠ j)
    (F : Finset (Finset (Fin n))) (hno : ¬ HasMatching F k) :
    ¬ HasMatching (shift i j F) k := by
  intro ⟨M, hMsub, hMcard, hMdisj⟩
  apply hno
  by_cases hMF : M ⊆ F
  · exact ⟨M, hMF, hMcard, hMdisj⟩
  rw [Finset.not_subset] at hMF
  rcases hMF with ⟨e0, he0M, he0F⟩
  have he0S : e0 ∈ shift i j F := hMsub he0M
  have hi_e0 : i ∈ e0 :=
    Finset.singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem he0S he0F)
  have hj_e0 : j ∉ e0 :=
    Finset.disjoint_singleton_left.mp (UV.disjoint_of_mem_compression_of_notMem he0S he0F)
  have he0'_mem : insert j (e0.erase i) ∈ F := by
    have h := UV.sup_sdiff_mem_of_mem_compression_of_notMem he0S he0F
    convert h using 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_singleton]
    by_cases hxj : x = j
    · subst hxj; simp [hij.symm]
    · by_cases hxi : x = i
      · subst hxi; simp [hxj]
      · simp [hxj, hxi]
  have hother_ni : ∀ e ∈ M, e ≠ e0 → i ∉ e := by
    intro e heM hne hi_e
    exact Finset.disjoint_left.mp (hMdisj heM he0M hne) hi_e hi_e0
  have hother_F : ∀ e ∈ M, e ≠ e0 → e ∈ F := by
    intro e heM hne
    by_contra heF
    have hi_e : i ∈ e := Finset.singleton_subset_iff.mp
      (UV.le_of_mem_compression_of_notMem (hMsub heM) heF)
    exact hother_ni e heM hne hi_e
  let e0' : Finset (Fin n) := insert j (e0.erase i)
  by_cases hexj : ∃ e1 ∈ M, j ∈ e1
  · rcases hexj with ⟨e1, he1M, hj_e1⟩
    have he1_ne : e1 ≠ e0 := fun h => hj_e0 (h ▸ hj_e1)
    have hi_e1 : i ∉ e1 := hother_ni e1 he1M he1_ne
    have he1S : e1 ∈ shift i j F := hMsub he1M
    have he1'_mem : insert i (e1.erase j) ∈ F := by
      have h := UV.sup_sdiff_mem_of_mem_compression he1S
        (Finset.singleton_subset_iff.mpr hj_e1)
        (Finset.disjoint_singleton_left.mpr hi_e1)
      convert h using 1
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_union, Finset.mem_singleton]
      by_cases hxi : x = i
      · subst hxi; simp [hij]
      · by_cases hxj : x = j
        · subst hxj; simp [hxi]
        · simp [hxi, hxj]
    let e1' : Finset (Fin n) := insert i (e1.erase j)
    let M0 : Finset (Finset (Fin n)) := (M.erase e0).erase e1
    have hM0_ni_nj : ∀ e ∈ M0, i ∉ e ∧ j ∉ e := by
      intro e he
      have h1 : e ≠ e1 := (Finset.mem_erase.mp he).1
      have h2 : e ∈ M.erase e0 := (Finset.mem_erase.mp he).2
      have h3 : e ≠ e0 := (Finset.mem_erase.mp h2).1
      have h4 : e ∈ M := (Finset.mem_erase.mp h2).2
      refine ⟨hother_ni e h4 h3, ?_⟩
      intro hj_e
      exact Finset.disjoint_left.mp (hMdisj h4 he1M h1) hj_e hj_e1
    have he0'_disj_e1' : Disjoint e0' e1' := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [e0', e1', Finset.mem_insert, Finset.mem_erase] at hx0 hx1
      rcases hx0 with rfl | ⟨hxi, hxe0⟩
      · rcases hx1 with hji | ⟨hjx, _⟩
        · exact hij hji.symm
        · exact hjx rfl
      · rcases hx1 with rfl | ⟨_, hxe1⟩
        · exact hxi rfl
        · exact Finset.disjoint_left.mp (hMdisj he0M he1M he1_ne.symm) hxe0 hxe1
    have he0'_ne_e1' : e0' ≠ e1' := by
      intro h
      have hj_in : j ∈ e1' := h ▸ Finset.mem_insert_self j (e0.erase i)
      simp [e1', hij.symm] at hj_in
    have he0'_not_M0 : e0' ∉ M0 := fun h => (hM0_ni_nj e0' h).2 (Finset.mem_insert_self _ _)
    have he1'_not_M0 : e1' ∉ M0 := fun h => (hM0_ni_nj e1' h).1 (Finset.mem_insert_self _ _)
    let M' : Finset (Finset (Fin n)) := insert e0' (insert e1' M0)
    refine ⟨M', ?_, ?_, ?_⟩
    · intro e he
      simp only [M', Finset.mem_insert] at he
      rcases he with rfl | rfl | heM0
      · exact he0'_mem
      · exact he1'_mem
      · have h2 := Finset.mem_erase.mp (Finset.mem_erase.mp heM0).2
        exact hother_F e h2.2 h2.1
    · rw [Finset.card_insert_of_notMem (by simp [he0'_ne_e1', he0'_not_M0]),
          Finset.card_insert_of_notMem he1'_not_M0]
      have he1_in : e1 ∈ M.erase e0 := Finset.mem_erase.mpr ⟨he1_ne, he1M⟩
      have hc1 : M0.card + 1 = (M.erase e0).card := Finset.card_erase_add_one he1_in
      have hc2 : (M.erase e0).card + 1 = M.card := Finset.card_erase_add_one he0M
      omega
    · intro a ha b hb hab
      have hdisj_M0_e0' : ∀ e ∈ M0, Disjoint e e0' := by
        intro e heM0
        rw [Finset.disjoint_left]
        intro x hxe hxe0'
        have h2 := Finset.mem_erase.mp (Finset.mem_erase.mp heM0).2
        simp only [e0', Finset.mem_insert, Finset.mem_erase] at hxe0'
        rcases hxe0' with rfl | ⟨_, hxe0⟩
        · exact (hM0_ni_nj e heM0).2 hxe
        · exact Finset.disjoint_left.mp (hMdisj h2.2 he0M h2.1) hxe hxe0
      have hdisj_M0_e1' : ∀ e ∈ M0, Disjoint e e1' := by
        intro e heM0
        rw [Finset.disjoint_left]
        intro x hxe hxe1'
        have h1 := Finset.mem_erase.mp heM0
        have h2 := Finset.mem_erase.mp h1.2
        simp only [e1', Finset.mem_insert, Finset.mem_erase] at hxe1'
        rcases hxe1' with rfl | ⟨_, hxe1⟩
        · exact (hM0_ni_nj e heM0).1 hxe
        · exact Finset.disjoint_left.mp (hMdisj h2.2 he1M h1.1) hxe hxe1
      simp only [M', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | rfl | ha0 <;> rcases hb with rfl | rfl | hb0
      · exact (hab rfl).elim
      · exact he0'_disj_e1'
      · exact (hdisj_M0_e0' b hb0).symm
      · exact he0'_disj_e1'.symm
      · exact (hab rfl).elim
      · exact (hdisj_M0_e1' b hb0).symm
      · exact hdisj_M0_e0' a ha0
      · exact hdisj_M0_e1' a ha0
      · exact hMdisj (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha0))
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb0)) hab
  · push Not at hexj
    let M0 : Finset (Finset (Fin n)) := M.erase e0
    have he0'_not_M0 : e0' ∉ M0 := fun h =>
      hexj e0' (Finset.mem_of_mem_erase h) (Finset.mem_insert_self _ _)
    let M' : Finset (Finset (Fin n)) := insert e0' M0
    refine ⟨M', ?_, ?_, ?_⟩
    · intro e he
      simp only [M', Finset.mem_insert] at he
      rcases he with rfl | heM0
      · exact he0'_mem
      · exact hother_F e (Finset.mem_of_mem_erase heM0) (Finset.ne_of_mem_erase heM0)
    · rw [Finset.card_insert_of_notMem he0'_not_M0, Finset.card_erase_add_one he0M, hMcard]
    · intro a ha b hb hab
      have hdisj_M0_e0' : ∀ e ∈ M0, Disjoint e e0' := by
        intro e heM0
        rw [Finset.disjoint_left]
        intro x hxe hxe0'
        have h2 := Finset.mem_erase.mp heM0
        simp only [e0', Finset.mem_insert, Finset.mem_erase] at hxe0'
        rcases hxe0' with rfl | ⟨_, hxe0⟩
        · exact hexj e h2.2 hxe
        · exact Finset.disjoint_left.mp (hMdisj h2.2 he0M h2.1) hxe hxe0
      simp only [M', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha0 <;> rcases hb with rfl | hb0
      · exact (hab rfl).elim
      · exact (hdisj_M0_e0' b hb0).symm
      · exact hdisj_M0_e0' a ha0
      · exact hMdisj (Finset.mem_of_mem_erase ha0) (Finset.mem_of_mem_erase hb0) hab

private def familyWeight {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ e ∈ F, ∑ x ∈ e, x.val

private lemma weight_shift_lt {n : ℕ} (i j : Fin n) (hij : i < j) (F : Finset (Finset (Fin n)))
    (e0 : Finset (Fin n)) (he0 : e0 ∈ F) (hj : j ∈ e0) (hi : i ∉ e0)
    (hnot : insert i (e0.erase j) ∉ F) :
    familyWeight (shift i j F) < familyWeight F := by
  have hne : i ≠ j := ne_of_lt hij
  let stay := F.filter (fun e => UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) e ∈ F)
  let move := F.filter (fun e => UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) e ∉ F)
  have hshift_eq : shift i j F = stay ∪ move.image (UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n))) := by
    unfold shift UV.compression
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, move]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hx⟩; exact ⟨a, ⟨ha, hx⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hna⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hna⟩
  have hdisj : Disjoint stay (move.image (UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hx1).1
  have hinj : Set.InjOn (UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n))) move :=
    UV.compress_injOn
  have hF_split : familyWeight F = (∑ e ∈ stay, ∑ x ∈ e, x.val) + (∑ e ∈ move, ∑ x ∈ e, x.val) := by
    unfold familyWeight
    rw [← Finset.sum_union (Finset.disjoint_filter_filter_not F _ _),
        Finset.filter_union_filter_not_eq]
  have hS_split : familyWeight (shift i j F) =
      (∑ e ∈ stay, ∑ x ∈ e, x.val) +
      (∑ e ∈ move, ∑ x ∈ UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) e, x.val) := by
    unfold familyWeight
    rw [hshift_eq, Finset.sum_union hdisj, Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
  rw [hS_split, hF_split]
  have hmove_lt : ∀ e ∈ move,
      (∑ x ∈ UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) e, x.val) <
      (∑ x ∈ e, x.val) := by
    intro e he
    have heF := (Finset.mem_filter.mp he).1
    have heN := (Finset.mem_filter.mp he).2
    rw [compress_singleton_eq i j hne e] at heN ⊢
    by_cases hc : j ∈ e ∧ i ∉ e
    · rw [ite_eq_left hc]
      have hi_er : i ∉ e.erase j := fun h => hc.2 (Finset.mem_of_mem_erase h)
      rw [Finset.sum_insert hi_er]
      have hsum_e : ∑ x ∈ e, x.val = j.val + ∑ x ∈ e.erase j, x.val :=
        (Finset.add_sum_erase e (fun x : Fin n => x.val) hc.1).symm
      rw [hsum_e]
      have : i.val < j.val := hij
      omega
    · rw [ite_eq_right hc] at heN
      exact (heN heF).elim
  have he0_move : e0 ∈ move := by
    refine Finset.mem_filter.mpr ⟨he0, ?_⟩
    rw [compress_singleton_eq i j hne e0, ite_eq_left ⟨hj, hi⟩]
    exact hnot
  have hlt : (∑ e ∈ move, ∑ x ∈ UV.compress ({i} : Finset (Fin n)) ({j} : Finset (Fin n)) e, x.val) <
      ∑ e ∈ move, ∑ x ∈ e, x.val :=
    Finset.sum_lt_sum (fun e he => le_of_lt (hmove_lt e he)) ⟨e0, he0_move, hmove_lt e0 he0_move⟩
  omega

private theorem exists_leftShifted_matchingFree {n r k : ℕ}
    (F : Finset (Finset (Fin n))) (hunif : ∀ e ∈ F, e.card = r) (hno : ¬ HasMatching F k) :
    ∃ F' : Finset (Finset (Fin n)),
      F'.card = F.card ∧ (∀ e ∈ F', e.card = r) ∧ ¬ HasMatching F' k ∧ IsLeftShifted F' := by
  classical
  suffices ∀ w : ℕ, ∀ F : Finset (Finset (Fin n)), familyWeight F = w →
      (∀ e ∈ F, e.card = r) → ¬ HasMatching F k →
      ∃ F' : Finset (Finset (Fin n)),
        F'.card = F.card ∧ (∀ e ∈ F', e.card = r) ∧ ¬ HasMatching F' k ∧ IsLeftShifted F' from
    this (familyWeight F) F rfl hunif hno
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro F hw hunif hno
    by_cases hls : IsLeftShifted F
    · exact ⟨F, rfl, hunif, hno, hls⟩
    · unfold IsLeftShifted at hls
      push Not at hls
      rcases hls with ⟨i, j, hij, e0, he0, hj, hi, hnot⟩
      have hlt : familyWeight (shift i j F) < w := by
        rw [← hw]
        exact weight_shift_lt i j hij F e0 he0 hj hi hnot
      obtain ⟨F', hcard', hunif', hno', hls'⟩ :=
        ih (familyWeight (shift i j F)) hlt (shift i j F) rfl
          (uniform_shift i j F hunif) (no_matching_shift i j (ne_of_lt hij) F hno)
      exact ⟨F', hcard'.trans (card_shift i j F), hunif', hno', hls'⟩

private theorem missing_diagonal {n s : ℕ} (hn : 2*(s+1) ≤ n)
    (F : Finset (Finset (Fin n))) (hm : ¬ Specs.hasMatchingSize F (s+1)) :
    ∃ i j : Fin n, i.val ≤ s ∧ j.val = 2*s+1-i.val ∧ ({i,j} : Finset (Fin n)) ∉ F := by
  classical
  let left (i : Fin (s+1)) : Fin n := ⟨i, by have := i.isLt; omega⟩
  let right (i : Fin (s+1)) : Fin n := ⟨2*s+1-i, by omega⟩
  let pair (i : Fin (s+1)) : Finset (Fin n) := {left i, right i}
  have cross (i j : Fin (s+1)) : left i ≠ right j := by
    intro h
    have he := congrArg Fin.val h
    change i.val = 2*s+1-j.val at he
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hinj : Function.Injective pair := by
    intro i j he
    have hv : left i ∈ pair j := he ▸ (by simp [pair])
    have hv' : left i = left j ∨ left i = right j := by simpa only [pair, Finset.mem_insert, Finset.mem_singleton] using hv
    exact Fin.ext (congrArg (fun x : Fin n => x.val) (hv'.resolve_right (cross i j)))
  have hdisj (i j : Fin (s+1)) (hne : i ≠ j) : Disjoint (pair i) (pair j) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h
    · exact hne (Fin.ext (congrArg (fun x : Fin n => x.val) h))
    · exact cross i j h
    · exact cross j i h.symm
    · apply hne
      apply Fin.ext
      have he := congrArg Fin.val h
      change 2*s+1-i.val = 2*s+1-j.val at he
      have hi := i.isLt
      have hj := j.isLt
      omega
  have hmiss : ∃ i : Fin (s+1), pair i ∉ F := by
    by_contra h
    push Not at h
    apply hm
    refine ⟨Finset.univ.image pair, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact h i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro e he f hf hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
      exact hdisj i j (fun hij => hne (congrArg pair hij))
  obtain ⟨i, hi⟩ := hmiss
  exact ⟨left i, right i, by have := i.isLt; exact Nat.le_of_lt_succ this, rfl, hi⟩

private theorem shifted_pair_down {n : ℕ} (F : Finset (Finset (Fin n)))
    (hshift : ∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F)
    {i j x y : Fin n} (hij : i < j) (hxy : x < y) (hx : i ≤ x) (hy : j ≤ y)
    (he : {x,y} ∈ F) : {i,j} ∈ F := by
  have hiy : i < y := lt_of_le_of_lt hx hxy
  have h₁ : {i,y} ∈ F := by
    rcases lt_or_eq_of_le hx with hlt | rfl
    · have hh := hshift i x hlt {x,y} he (by simp) (by simp [ne_of_lt hlt, ne_of_lt hiy])
      simpa [ne_of_lt hxy, ne_of_gt hxy] using hh
    · exact he
  rcases lt_or_eq_of_le hy with hlt | rfl
  · have hh := hshift j y hlt {i,y} h₁ (by simp) (by simp [ne_of_gt hij, ne_of_lt hlt])
    simpa [ne_of_lt hiy, ne_of_gt hiy, Finset.pair_comm] using hh
  · exact h₁

private theorem count_shifted_edges {n : ℕ} (F : Finset (Finset (Fin n)))
    (hF : ∀ e ∈ F, e.card = 2)
    (hshift : ∀ i j : Fin n, i < j → ∀ e ∈ F, j ∈ e → i ∉ e → insert i (e.erase j) ∈ F)
    (i j : Fin n) (hij : i < j) (hnot : ({i,j} : Finset (Fin n)) ∉ F) :
    F.card ≤ n.choose 2 - (n-i.val).choose 2 + (j.val-i.val).choose 2 := by
  let U : Finset (Finset (Fin n)) := Finset.univ.powersetCard 2
  let T : Finset (Fin n) := Finset.Ici i
  let R : Finset (Fin n) := Finset.Ico i j
  have hsub : T.powersetCard 2 ⊆ U := Finset.powersetCard_mono (Finset.subset_univ T)
  have key : F ⊆ (U \ T.powersetCard 2) ∪ R.powersetCard 2 := by
    intro e he
    have hcard := hF e he
    have hh : e ∈ U := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
    by_cases ht : e ∈ T.powersetCard 2
    · apply Finset.mem_union_right
      obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
      have ordered (x y : Fin n) (hxy : x < y) (ht : ({x,y} : Finset (Fin n)) ∈ T.powersetCard 2)
          (he : ({x,y} : Finset (Fin n)) ∈ F) : ({x,y} : Finset (Fin n)) ∈ R.powersetCard 2 := by
        have H := (Finset.mem_powersetCard.mp ht).1
        have hx : i ≤ x := Finset.mem_Ici.mp (H (by simp))
        have hy : y < j := by
          by_contra Hn
          exact hnot (shifted_pair_down F hshift hij hxy hx (le_of_not_gt Hn) he)
        refine Finset.mem_powersetCard.mpr ⟨?_, (Finset.mem_powersetCard.mp ht).2⟩
        intro z hz
        have h := H hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_Ico.mpr ⟨hx, hxy.trans hy⟩
        · exact Finset.mem_Ico.mpr ⟨Finset.mem_Ici.mp h, hy⟩
      rcases lt_or_gt_of_ne hab with h | h
      · exact ordered a b h ht he
      · rw [Finset.pair_comm] at ht he ⊢
        exact ordered b a h ht he
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hh, ht⟩)
  calc
    F.card ≤ ((U \ T.powersetCard 2) ∪ R.powersetCard 2).card := Finset.card_le_card key
    _ ≤ (U \ T.powersetCard 2).card + (R.powersetCard 2).card := Finset.card_union_le _ _
    _ = _ := by simp [Finset.card_sdiff_of_subset hsub, U, T, R, Fin.card_Ici, Fin.card_Ico, Finset.card_powersetCard]

private noncomputable def Q (n s t : ℝ) : ℝ :=
  n*(n-1) - (n-t)*(n-t-1) + (2*s+1-2*t)*(2*s-2*t)

private theorem Q_le_max (n s t : ℝ) (hs : 0 < s) (ht₀ : 0 ≤ t) (ht₁ : t ≤ s) :
    Q n s t ≤ max (Q n s 0) (Q n s s) := by
  have h : s * Q n s t =
       (s-t)*Q n s 0 + t*Q n s s - 3*s*t*(s-t) := by unfold Q; ring
  have h0 := mul_le_mul_of_nonneg_left (le_max_left (Q n s 0) (Q n s s)) (sub_nonneg.mpr ht₁)
  have h1 := mul_le_mul_of_nonneg_left (le_max_right (Q n s 0) (Q n s s)) ht₀
  have h2 : 0 ≤ 3*s*t*(s-t) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs.le) ht₀) (sub_nonneg.mpr ht₁)
  apply le_of_mul_le_mul_left _ hs
  rw [h]
  nlinarith

private def boundary (n s t : ℕ) : ℕ :=
  n.choose 2 - (n-t).choose 2 + (2*s+1-2*t).choose 2

private theorem twice_choose_two (a : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a.choose 2 : ℝ) = (a : ℝ) * ((a : ℝ)-1) := by
  have h := Nat.add_one_mul_choose_eq (a-1) 1
  rw [show a-1+1=a by omega, Nat.choose_one_right] at h
  have H : (a : ℝ) * ((a-1 : ℕ) : ℝ) = (a.choose 2 : ℝ) * 2 := by exact_mod_cast h
  rw [Nat.cast_sub ha, Nat.cast_one] at H
  linarith

private theorem boundary_cast (n s t : ℕ) (hn : 2*(s+1) ≤ n) (ht : t ≤ s) :
    (2 : ℝ) * (boundary n s t : ℝ) = Q n s t := by
  unfold boundary Q
  have H : (n-t).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le _ _)
  rw [Nat.cast_add, Nat.cast_sub H, mul_add, mul_sub, twice_choose_two n (by omega),
    twice_choose_two (n-t) (by omega), twice_choose_two (2*s+1-2*t) (by omega)]
  push_cast [Nat.cast_sub (show t ≤ n by omega), Nat.cast_sub (show 2*t ≤ 2*s+1 by omega)]
  ring

private theorem boundary_graph_bound (n s t : ℕ) (hn : 2*(s+1) ≤ n) (hs : 1 ≤ s) (ht : t ≤ s) :
    boundary n s t ≤ max (n.choose 2 - (n-s).choose 2) ((2*(s+1)-1).choose 2) := by
  have h := Q_le_max (n : ℝ) (s : ℝ) (t : ℝ) (by exact_mod_cast (show 0 < s by omega)) (by positivity) (by exact_mod_cast ht)
  rw [← boundary_cast n s t hn ht, ← boundary_cast n s s hn (by omega)] at h
  have h0 := boundary_cast n s 0 hn (by omega)
  push_cast at h0
  rw [← h0] at h
  have bound : boundary n s t ≤ max (boundary n s 0) (boundary n s s) := by
    rcases le_total (boundary n s 0) (boundary n s s) with hle | hle
    · rw [max_eq_right hle]
      have hle' : (2:ℝ) * (boundary n s 0 : ℝ) ≤ 2 * (boundary n s s : ℝ) := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by norm_num)
      rw [max_eq_right hle'] at h
      have hc : (boundary n s t : ℝ) ≤ (boundary n s s : ℝ) := by linarith
      exact_mod_cast hc
    · rw [max_eq_left hle]
      have hle' : (2:ℝ) * (boundary n s s : ℝ) ≤ 2 * (boundary n s 0 : ℝ) := by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by norm_num)
      rw [max_eq_left hle'] at h
      have hc : (boundary n s t : ℝ) ≤ (boundary n s 0 : ℝ) := by linarith
      exact_mod_cast hc
  have h0' : boundary n s 0 = (2*(s+1)-1).choose 2 := by
    simp [boundary, show 2*s+1 = 2*(s+1)-1 by omega]
  have hs' : boundary n s s = n.choose 2 - (n-s).choose 2 := by
    simp [boundary, show 2*s+1-2*s = 1 by omega]
  rw [h0', hs', max_comm] at bound
  exact bound

theorem k2_erdos_gallai_ok : ErdosHypergraphMatchingDag.Specs.GraphCaseK2ErdosGallaiEliminatorSpec := by
  intro n s hs hn F hF hM
  have hsame (G : Finset (Finset (Fin n))) : HasMatching G (s+1) ↔ Specs.hasMatchingSize G (s+1) := by
    constructor
    · rintro ⟨M, hsub, hcard, hdisj⟩
      exact ⟨M, hsub, hcard, fun e he f hf hne => hdisj he hf hne⟩
    · rintro ⟨M, hsub, hcard, hdisj⟩
      exact ⟨M, hsub, hcard, by intro a ha b hb hne; exact hdisj a ha b hb hne⟩
  obtain ⟨G, hcard, hG, hGno, hShift⟩ := exists_leftShifted_matchingFree F hF (fun hm => hM ((hsame F).mp hm))
  obtain ⟨i, j, hi, hj, he⟩ := missing_diagonal hn G (fun hm => hGno ((hsame G).mpr hm))
  have hij : i < j := by change i.val < j.val; omega
  have hcount := count_shifted_edges G hG hShift i j hij he
  rw [show j.val-i.val = 2*s+1-2*i.val by omega] at hcount
  rw [← hcard]
  exact hcount.trans (boundary_graph_bound n s i.val hn hs hi)

end ErdosHypergraphMatchingDag.GraphCaseK2ErdosGallaiEliminator
