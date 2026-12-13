/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ListEdgeColoringDegreeMultBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ListEdgeColoringDegreeMultBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under li/list-edge-coloring-degree-mult/ (exclude .lake/) -/

import Mathlib.Data.Int.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- @donor: tight-hall-neighborhood-block | A tight finite Hall block supplies a matching onto its entire neighborhood. -/
section CrowdSharpDonor

namespace CrowdSharpLocalList

/-- A minimum nonempty set with at most as many neighbors as elements
admits a matching whose image is its entire neighborhood. -/
theorem tight_hall_block {U W : Type*} [DecidableEq U] [DecidableEq W]
    (B : Finset W) (N : W → Finset U) (hB : B.Nonempty)
    (hN : ∀ w ∈ B, (N w).Nonempty) (hsmall : (B.biUnion N).card ≤ B.card) :
    ∃ X : Finset W, X.Nonempty ∧ X ⊆ B ∧
      ∃ f : X → U, Function.Injective f ∧
        (∀ w : X, f w ∈ N w) ∧ Set.range f = ↑(X.biUnion N) := by
  classical
  let pool := B.powerset.filter fun X => X.Nonempty ∧ (X.biUnion N).card ≤ X.card
  have hbpool : B ∈ pool := by simp [pool, hB, hsmall]
  obtain ⟨X, hX, hmin⟩ := Finset.exists_min_image pool Finset.card ⟨B, hbpool⟩
  obtain ⟨hXB, hx, hle⟩ : X ⊆ B ∧ X.Nonempty ∧ (X.biUnion N).card ≤ X.card := by
    simpa [pool] using hX
  have hmono {Y : Finset W} (hy : Y ⊆ X) : Y.biUnion N ⊆ X.biUnion N := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨w, hw, hu⟩
    exact Finset.mem_biUnion.mpr ⟨w, hy hw, hu⟩
  have hstrict {Y : Finset W} (hy : Y ⊂ X) (hne : Y.Nonempty) :
      Y.card < (Y.biUnion N).card := by
    by_contra! ht
    have hpool : Y ∈ pool := by simp [pool, hy.subset.trans hXB, hne, ht]
    exact (Nat.not_le_of_lt (Finset.card_lt_card hy)) (hmin Y hpool)
  have hcard : X.card ≤ (X.biUnion N).card := by
    obtain ⟨w, hw⟩ := hx
    by_cases hy : (X.erase w).Nonempty
    · have hlt := hstrict (Finset.erase_ssubset hw) hy
      have hm := Finset.card_le_card (hmono (Finset.erase_subset w X))
      rw [Finset.card_erase_of_mem hw] at hlt
      omega
    · have hzero := Finset.not_nonempty_iff_eq_empty.mp hy
      have hsingle := Finset.insert_erase hw
      rw [hzero] at hsingle
      simpa [← hsingle] using Finset.card_pos.mpr (hN w (hXB hw))
  have hall : ∀ S : Finset X, S.card ≤ (S.biUnion (fun w : X => N w)).card := by
    intro S
    let Y : Finset W := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hY : Y ⊆ X := by
      intro w hw
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hw
      exact z.property
    have he : S.biUnion (fun w : X => N w) = Y.biUnion N := by
      ext u
      simp [Y]
    rw [he, ← Finset.card_map (f := ⟨Subtype.val, Subtype.val_injective⟩) (s := S)]
    change Y.card ≤ (Y.biUnion N).card
    rcases eq_or_ne Y X with heq | hne
    · simpa only [heq] using hcard
    · by_cases hn : Y.Nonempty
      · exact (hstrict (ssubset_of_subset_of_ne hY hne) hn).le
      · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun w : X => N w)).mp hall
  let image : Finset U := Finset.univ.map ⟨f, hf⟩
  have hsub : image ⊆ X.biUnion N := by
    intro u hu
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hu
    exact Finset.mem_biUnion.mpr ⟨w, w.property, hmem w⟩
  have he : image = X.biUnion N := Finset.eq_of_subset_of_card_le hsub (by
    simpa [image] using hle)
  refine ⟨X, hx, hXB, f, hf, hmem, ?_⟩
  rw [← he]
  ext u
  simp [image]

end CrowdSharpLocalList

example : ∃ X : Finset ℕ, X.Nonempty ∧ X ⊆ {0} ∧
    ∃ f : X → ℕ, Function.Injective f ∧ (∀ w : X, f w ∈ ({0} : Finset ℕ)) ∧
      Set.range f = ↑(X.biUnion (fun _ : ℕ => ({0} : Finset ℕ))) :=
  CrowdSharpLocalList.tight_hall_block ({0} : Finset ℕ) (fun _ => {0})
    (by simp) (by intros; simp) (by simp)

end CrowdSharpDonor
/- @end_donor -/

/- The rank construction and cut argument follow Borodin, Kostochka, and Woodall,
   List Edge and List Total Colourings of Multigraphs, JCTB 71 (1997), Theorems 3 and 4.
   The kernel-to-list argument reuses ChubbyChaCha's accepted CrowdSharp Galvin proof. -/

#print axioms CrowdSharpLocalList.tight_hall_block

namespace CrowdSharpLocalList

open Finset

variable {V : Type*} [DecidableEq V]

def left (E : Finset (V × V)) (u : V) := E.filter (fun e => e.1 = u)
def right (E : Finset (V × V)) (v : V) := E.filter (fun e => e.2 = v)

theorem neighbor_closed_matching (E : Finset (V × V)) (hne : E.Nonempty)
    (hs : (E.image Prod.fst).card ≤ (E.image Prod.snd).card) :
    ∃ M : Finset (V × V), M.Nonempty ∧ M ⊆ E ∧
      (∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f) ∧
      (∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f) ∧
      (∀ e ∈ E, (right M e.2).Nonempty → (left M e.1).Nonempty) := by
  classical
  let B := E.image Prod.snd
  let N (w : V) := (right E w).image Prod.fst
  have hB : B.Nonempty := hne.image _
  have hN (w) (hw : w ∈ B) : (N w).Nonempty := by
    obtain ⟨e, he, hew⟩ := Finset.mem_image.mp hw
    exact ⟨e.1, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hew⟩, rfl⟩⟩
  have hsub : B.biUnion N ⊆ E.image Prod.fst := by
    intro u hu
    obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨e, (Finset.mem_filter.mp he).1, rfl⟩
  obtain ⟨X, hx, _, f, hf, hn, hr⟩ :=
    tight_hall_block B N hB hN ((Finset.card_le_card hsub).trans hs)
  let m (w : X) : V × V := (f w, w)
  have hm (w : X) : m w ∈ E := by
    obtain ⟨e, he, h1⟩ := Finset.mem_image.mp (hn w)
    have he' := Finset.mem_filter.mp he
    have : e = m w := Prod.ext h1 he'.2
    exact this ▸ he'.1
  let M := Finset.univ.image m
  obtain ⟨w, hw⟩ := hx
  refine ⟨M, ⟨m ⟨w,hw⟩, Finset.mem_image.mpr ⟨⟨w,hw⟩, Finset.mem_univ _, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
    exact hm w
  · intro e he g hg h
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hg
    exact congrArg m (hf h)
  · intro e he g hg h
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hg
    exact congrArg m (Subtype.ext h)
  · intro e he hk
    obtain ⟨g, hg⟩ := hk
    obtain ⟨hgM, hgw⟩ := Finset.mem_filter.mp hg
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hgM
    have hw' : e.2 ∈ X := hgw ▸ w.property
    have heu : e.1 ∈ X.biUnion N := Finset.mem_biUnion.mpr
      ⟨e.2, hw', Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he,rfl⟩,rfl⟩⟩
    have hru : e.1 ∈ Set.range f := hr.symm ▸ heu
    obtain ⟨z, hz⟩ := hru
    exact ⟨m z, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩,hz⟩⟩

end CrowdSharpLocalList

#print axioms CrowdSharpLocalList.neighbor_closed_matching


namespace CrowdSharpLocalList

open Finset

variable {V : Type*} [DecidableEq V]

def sees (r : V × V → ℤ) (a b : V × V) : Prop :=
  (a.1 = b.1 ∧ r a < r b) ∨ (a.2 = b.2 ∧ r b < r a)

instance (r : V × V → ℤ) : DecidableRel (sees r) := fun a b => by
  unfold sees
  infer_instance

def GoodRank (E : Finset (V × V)) (r : V × V → ℤ) : Prop :=
  (∀ a ∈ E, ∀ b ∈ E, a.1 = b.1 → r a = r b → a = b) ∧
  (∀ a ∈ E, ∀ b ∈ E, a.2 = b.2 → r a = r b → a = b) ∧
  ∀ a ∈ E, (E.filter (sees r a)).card < max (left E a.1).card (right E a.2).card

theorem extend_rank (E M : Finset (V × V)) (hne : M.Nonempty) (hME : M ⊆ E)
    (hl : ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f)
    (hr : ∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f)
    (hc : ∀ e ∈ E, (right M e.2).Nonempty → (left M e.1).Nonempty)
    (r : V × V → ℤ) (hgood : GoodRank (E \ M) r) : ∃ R, GoodRank E R := by
  classical
  let D := E \ M
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image E r (hne.mono hME)
  let R (a : V × V) := if a ∈ M then r k - 1 else r a
  have hlt a (ha : a ∈ E) (ham : a ∉ M) : r k - 1 < r a := by
    have := hk a ha
    omega
  have hproper (p : (V × V) → V)
      (hM : ∀ a ∈ M, ∀ b ∈ M, p a = p b → a = b)
      (hD : ∀ a ∈ D, ∀ b ∈ D, p a = p b → r a = r b → a = b) :
      ∀ a ∈ E, ∀ b ∈ E, p a = p b → R a = R b → a = b := by
    intro a ha b hb hp he
    by_cases am : a ∈ M <;> by_cases bm : b ∈ M
    · exact hM a am b bm hp
    · simp [R,am,bm] at he
      exact (ne_of_lt (hlt b hb bm) he).elim
    · simp [R,am,bm] at he
      exact (ne_of_gt (hlt a ha am) he).elim
    · exact hD a (mem_sdiff.mpr ⟨ha,am⟩) b (mem_sdiff.mpr ⟨hb,bm⟩) hp (by simpa [R,am,bm] using he)
  refine ⟨R, hproper Prod.fst hl hgood.1, hproper Prod.snd hr hgood.2.1, ?_⟩
  intro a ha
  by_cases am : a ∈ M
  · have hsub : E.filter (sees R a) ⊆ (left E a.1).erase a := by
      intro b hb
      obtain ⟨hbe, hb'⟩ := mem_filter.mp hb
      have hba : b ≠ a := by
        rintro rfl
        simpa [sees] using hb'
      have hleft : b.1 = a.1 := by
        rcases hb' with hh | hh
        · exact hh.1.symm
        · by_cases bm : b ∈ M
          · simp [R,am,bm] at hh
          · exact (not_lt_of_ge (hlt b hbe bm).le (by simpa [R,am,bm] using hh.2)).elim
      exact mem_erase.mpr ⟨hba,mem_filter.mpr ⟨hbe,hleft⟩⟩
    have hcard := card_le_card hsub
    have hamem : a ∈ left E a.1 := mem_filter.mpr ⟨ha,rfl⟩
    have hp : 0 < (left E a.1).card := card_pos.mpr ⟨a,hamem⟩
    rw [card_erase_of_mem hamem] at hcard
    exact lt_of_lt_of_le (by omega) (le_max_left _ _)
  · have had : a ∈ D := mem_sdiff.mpr ⟨ha,am⟩
    have hsub : E.filter (sees R a) ⊆ (D.filter (sees r a)) ∪ right M a.2 := by
      intro b hb
      obtain ⟨hbe,hb'⟩ := mem_filter.mp hb
      by_cases bm : b ∈ M
      · apply mem_union_right
        have hb2 : b.2 = a.2 := by
          rcases hb' with hh | hh
          · exact (not_lt_of_ge (hlt a ha am).le (by simpa [R,am,bm] using hh.2)).elim
          · exact hh.1.symm
        exact mem_filter.mpr ⟨bm,hb2⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbe,bm⟩,by simpa [sees,R,am,bm] using hb'⟩)
    have hcard := (card_le_card hsub).trans (card_union_le _ _)
    have hrec := hgood.2.2 a had
    change (D.filter (sees r a)).card < max (left D a.1).card (right D a.2).card at hrec
    have hsum (p : (V × V) → V) (v : V) :
        (D.filter (fun e => p e = v)).card + (M.filter (fun e => p e = v)).card =
          (E.filter (fun e => p e = v)).card := by
      have hm : M.filter (fun e => p e = v) ⊆ E.filter (fun e => p e = v) := by
        intro e he
        exact mem_filter.mpr ⟨hME (mem_filter.mp he).1,(mem_filter.mp he).2⟩
      have hd : D.filter (fun e => p e = v) =
          E.filter (fun e => p e = v) \ M.filter (fun e => p e = v) := by
        ext e
        simp only [D,mem_filter,mem_sdiff]
        tauto
      rw [hd]
      exact card_sdiff_add_card_eq_card hm
    have hleft := hsum Prod.fst a.1
    have hright := hsum Prod.snd a.2
    change (left D a.1).card + (left M a.1).card = (left E a.1).card at hleft
    change (right D a.2).card + (right M a.2).card = (right E a.2).card at hright
    by_cases hmn : (right M a.2).Nonempty
    · have hpos := card_pos.mpr (hc a ha hmn)
      obtain ⟨b,hb⟩ := hmn
      have he : right M a.2 = {b} := by
        ext e
        constructor
        · intro he
          apply mem_singleton.mpr
          obtain ⟨hem,heq⟩ := mem_filter.mp he
          obtain ⟨hbm,hbq⟩ := mem_filter.mp hb
          exact hr e hem b hbm (heq.trans hbq.symm)
        · intro he
          simpa only [mem_singleton.mp he] using hb
      rw [he,card_singleton] at hcard hright
      omega
    · have hzero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hmn)
      rw [hzero] at hcard hright
      omega

end CrowdSharpLocalList

#print axioms CrowdSharpLocalList.extend_rank


namespace CrowdSharpLocalList

open Finset

variable {V : Type*} [DecidableEq V]

def swapEdges (E : Finset (V × V)) := E.map ⟨Prod.swap, Prod.swap_injective⟩

@[simp] theorem mem_swapEdges (E : Finset (V × V)) (a : V × V) :
    a ∈ swapEdges E ↔ a.swap ∈ E := by
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    exact hb
  · intro ha
    exact mem_map.mpr ⟨a.swap,ha,rfl⟩

theorem swap_rank (E : Finset (V × V)) (r : V × V → ℤ) (hr : GoodRank E r) :
    GoodRank (swapEdges E) (fun a => -r a.swap) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha b hb h h'
    exact Prod.swap_injective (hr.2.1 _ ((mem_swapEdges _ _).mp ha) _
      ((mem_swapEdges _ _).mp hb) h (neg_injective h'))
  · intro a ha b hb h h'
    exact Prod.swap_injective (hr.1 _ ((mem_swapEdges _ _).mp ha) _
      ((mem_swapEdges _ _).mp hb) h (neg_injective h'))
  · intro a ha
    have h := hr.2.2 _ ((mem_swapEdges _ _).mp ha)
    have hsee : (swapEdges E).filter (sees (fun a => -r a.swap) a) =
        swapEdges (E.filter (sees r a.swap)) := by
      ext b
      simp only [mem_filter,mem_swapEdges,sees,Prod.fst_swap,Prod.snd_swap]
      rw [show -r a.swap < -r b.swap ↔ r b.swap < r a.swap by omega, show -r b.swap < -r a.swap ↔ r a.swap < r b.swap by omega]
      tauto
    have hl : left (swapEdges E) a.1 = swapEdges (right E a.1) := by
      ext b
      simp [left,right]
    have hr' : right (swapEdges E) a.2 = swapEdges (left E a.2) := by
      ext b
      simp [left,right]
    rw [hsee,hl,hr']
    simpa only [swapEdges,card_map,max_comm,Prod.fst_swap,Prod.snd_swap] using h

theorem exists_good_rank (E : Finset (V × V)) : ∃ r, GoodRank E r := by
  classical
  refine Finset.strongInductionOn E ?_
  intro E ih
  by_cases hn : E.Nonempty
  · by_cases hs : (E.image Prod.fst).card ≤ (E.image Prod.snd).card
    · obtain ⟨M,hM,hsub,hl,hr,hc⟩ := neighbor_closed_matching E hn hs
      have hlt : E \ M ⊂ E := by
        obtain ⟨m,hm⟩ := hM
        exact (ssubset_iff_of_subset sdiff_subset).mpr ⟨m,hsub hm, fun hs => (mem_sdiff.mp hs).2 hm⟩
      obtain ⟨r,hr'⟩ := ih _ hlt
      exact extend_rank E M hM hsub hl hr hc r hr'
    · let F := swapEdges E
      have hF : F.Nonempty := by simpa [F,swapEdges] using hn
      have hl : F.image Prod.fst = E.image Prod.snd := by
        ext a
        simp [F,swapEdges, mem_image, Prod.exists]
      have hr : F.image Prod.snd = E.image Prod.fst := by
        ext a
        simp [F,swapEdges, mem_image, Prod.exists]
      have ht : (F.image Prod.fst).card ≤ (F.image Prod.snd).card := by
        rw [hl,hr]
        omega
      obtain ⟨M,hM,hsub,hml,hmr,hc⟩ := neighbor_closed_matching F hF ht
      let D := E \ swapEdges M
      have hlt : D ⊂ E := by
        obtain ⟨m,hm⟩ := hM
        refine (ssubset_iff_of_subset sdiff_subset).mpr ⟨m.swap, (mem_swapEdges _ _).mp (hsub hm), ?_⟩
        intro hd
        exact (mem_sdiff.mp hd).2 ((mem_swapEdges _ _).mpr hm)
      obtain ⟨r,hr'⟩ := ih D hlt
      have hD : swapEdges D = F \ M := by
        ext a
        simp [D,F]
      have hs' := swap_rank D r hr'
      rw [hD] at hs'
      obtain ⟨R,hR⟩ := extend_rank F M hM hsub hml hmr hc _ hs'
      have he : swapEdges F = E := by
        ext a
        simp [F]
      exact ⟨_, he ▸ swap_rank F R hR⟩
  · have he := not_nonempty_iff_eq_empty.mp hn
    subst E
    exact ⟨fun _ => 0, by simp [GoodRank]⟩

end CrowdSharpLocalList

#print axioms CrowdSharpLocalList.exists_good_rank


namespace CrowdSharpLocalList
def IsKernel {α : Type} (edge : α → α → Prop) (S K : Finset α) : Prop :=
  K ⊆ S ∧ (∀ a ∈ K, ∀ b ∈ K, ¬ edge a b) ∧
  (∀ a ∈ S, a ∉ K → ∃ b ∈ K, edge a b)

theorem colorFromKernels {α : Type} [DecidableEq α] (edge : α → α → Prop)
    [DecidableRel edge] (kernels : ∀ S : Finset α, ∃ K, IsKernel edge S K)
    (U : Finset α) (lists : α → Finset ℕ)
    (enough : ∀ a ∈ U, (U.filter (edge a)).card + 1 ≤ (lists a).card) :
    ∃ color : α → ℕ, (∀ a ∈ U, color a ∈ lists a) ∧
      (∀ a ∈ U, ∀ b ∈ U, edge a b → color a ≠ color b) := by
  revert lists
  refine Finset.strongInductionOn U ?_
  intro U ih lists enough
  next =>
    by_cases hU : U.Nonempty
    · obtain ⟨v, hv⟩ := hU
      have hp : 0 < (lists v).card := by have := enough v hv; omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hp
      let S := U.filter fun a => c ∈ lists a
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, hc⟩
      obtain ⟨K, hsub, hind, hdom⟩ := kernels S
      have hKU : K ⊆ U := hsub.trans (Finset.filter_subset _ _)
      have hK : K.Nonempty := by
        by_cases hvK : v ∈ K
        · exact ⟨v, hvK⟩
        · obtain ⟨b, hb, _⟩ := hdom v hvS hvK
          exact ⟨b, hb⟩
      let W := U \ K
      have hWU : W ⊆ U := Finset.sdiff_subset
      have hW : W ⊂ U := by
        obtain ⟨b, hb⟩ := hK
        exact (Finset.ssubset_iff_of_subset hWU).mpr
          ⟨b, hKU hb, fun hbW => (Finset.mem_sdiff.mp hbW).2 hb⟩
      have newEnough : ∀ a ∈ W, (W.filter (edge a)).card + 1 ≤ ((lists a).erase c).card := by
        intro a ha
        have hau := hWU ha
        have hbase := enough a hau
        have subNeighbors : W.filter (edge a) ⊆ U.filter (edge a) := by
          intro b hb
          obtain ⟨hbw, he⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨hWU hbw, he⟩
        by_cases hca : c ∈ lists a
        · have haS : a ∈ S := Finset.mem_filter.mpr ⟨hau, hca⟩
          obtain ⟨b, hb, he⟩ := hdom a haS (Finset.mem_sdiff.mp ha).2
          have hmiss : W.filter (edge a) ⊂ U.filter (edge a) :=
            (Finset.ssubset_iff_of_subset subNeighbors).mpr
              ⟨b, Finset.mem_filter.mpr ⟨hKU hb, he⟩,
                fun hm => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 hb⟩
          have hcard := Finset.card_lt_card hmiss
          rw [Finset.card_erase_of_mem hca]
          omega
        · rw [Finset.erase_eq_of_notMem hca]
          have hcard := Finset.card_le_card subNeighbors
          omega
      obtain ⟨old, hold, hproper⟩ := ih W hW (fun a => (lists a).erase c) newEnough
      let color a := if a ∈ K then c else old a
      refine ⟨color, ?_, ?_⟩
      · intro a ha
        by_cases haK : a ∈ K
        · simpa [color, haK] using (Finset.mem_filter.mp (hsub haK)).2
        · simpa [color, haK] using (Finset.mem_erase.mp (hold a (Finset.mem_sdiff.mpr ⟨ha, haK⟩))).2
      · intro a ha b hb he
        by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K
        · exact False.elim (hind a haK b hbK he)
        · have hn := (Finset.mem_erase.mp (hold b (Finset.mem_sdiff.mpr ⟨hb, hbK⟩))).1
          simpa [color, haK, hbK] using hn.symm
        · have hn := (Finset.mem_erase.mp (hold a (Finset.mem_sdiff.mpr ⟨ha, haK⟩))).1
          simpa [color, haK, hbK] using hn
        · simpa [color, haK, hbK] using
            hproper a (Finset.mem_sdiff.mpr ⟨ha, haK⟩) b (Finset.mem_sdiff.mpr ⟨hb, hbK⟩) he
    · exact ⟨fun _ => 0, fun a ha => (hU ⟨a, ha⟩).elim, fun a ha => (hU ⟨a, ha⟩).elim⟩


end CrowdSharpLocalList
namespace CrowdSharpLocalList

open Finset

variable {V : Type} [DecidableEq V]

theorem sees_kernels (r : V × V → ℤ) (E : Finset (V × V))
    (hl : ∀ a ∈ E, ∀ b ∈ E, a.1 = b.1 → r a = r b → a = b)
    (hr : ∀ a ∈ E, ∀ b ∈ E, a.2 = b.2 → r a = r b → a = b)
    (S : Finset (V × V)) (hSE : S ⊆ E) : ∃ K, IsKernel (sees r) S K := by
  classical
  revert hSE
  refine Finset.strongInductionOn S ?_
  intro S ih hSE
  let best := S.filter fun a => ∀ b ∈ S, b.1 = a.1 → r b ≤ r a
  have hb (a) : a ∈ best ↔ a ∈ S ∧ ∀ b ∈ S, b.1 = a.1 → r b ≤ r a := mem_filter
  have hrow (a) (ha : a ∈ S) : ∃ b ∈ best, b.1 = a.1 := by
    have hne : (left S a.1).Nonempty := ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
    obtain ⟨b,hb',hmax⟩ := Finset.exists_max_image _ r hne
    obtain ⟨hbS,hrow⟩ := mem_filter.mp hb'
    exact ⟨b,(hb b).mpr ⟨hbS, fun c hc h => hmax c (mem_filter.mpr ⟨hc,h.trans hrow⟩)⟩,hrow⟩
  have hrowuniq (a) (ha : a ∈ best) (b) (hb' : b ∈ best) (h : a.1 = b.1) : a = b := by
    have ⟨haS,haMax⟩ := (hb _).mp ha
    have ⟨hbS,hbMax⟩ := (hb _).mp hb'
    exact hl _ (hSE haS) _ (hSE hbS) h (le_antisymm (hbMax _ haS h) (haMax _ hbS h.symm))
  by_cases hcol : ∀ a ∈ best, ∀ b ∈ best, a.2 = b.2 → a = b
  · refine ⟨best,fun a ha => ((hb a).mp ha).1, ?_, ?_⟩
    · intro a ha b hb' hs
      obtain he | he := hs
      · have h := hrowuniq a ha b hb' he.1
        exact (lt_irrefl _ (h ▸ he.2))
      · have h := hcol a ha b hb' he.1
        exact (lt_irrefl _ (h ▸ he.2))
    · intro a ha han
      obtain ⟨b,hb',hab⟩ := hrow a ha
      have hmax := ((hb _).mp hb').2 a ha hab.symm
      have hn : r a ≠ r b := by
        intro he
        have hh := hl a (hSE ha) b (hSE ((hb _).mp hb').1) hab.symm he
        exact han (hh ▸ hb')
      exact ⟨b,hb',Or.inl ⟨hab.symm,lt_of_le_of_ne hmax hn⟩⟩
  · push_neg at hcol
    obtain ⟨a,ha,b,hb',hab,hn⟩ := hcol
    have hne : r a ≠ r b := fun h => hn (hr _ (hSE ((hb _).mp ha).1) _ (hSE ((hb _).mp hb').1) hab h)
    have eraseWorse (a b : V × V) (ha : a ∈ best) (hb' : b ∈ best)
        (hab : a.2 = b.2) (hbetter : r b < r a) : ∃ K, IsKernel (sees r) S K := by
      have haS := ((hb _).mp ha).1
      have hbS := ((hb _).mp hb').1
      let T := S.erase a
      have hT : T ⊂ S := erase_ssubset haS
      obtain ⟨K,hK,hi,hd⟩ := ih T hT (hT.subset.trans hSE)
      refine ⟨K,hK.trans hT.subset,hi,?_⟩
      intro e he hen
      by_cases hea : e = a
      · subst e
        by_cases hbk : b ∈ K
        · exact ⟨b,hbk,Or.inr ⟨hab,hbetter⟩⟩
        · have hbt : b ∈ T := mem_erase.mpr ⟨fun he => (lt_irrefl _ (he ▸ hbetter)),hbS⟩
          obtain ⟨c,hc,he⟩ := hd _ hbt hbk
          rcases he with he | he
          · exact (not_lt_of_ge (((hb _).mp hb').2 _ (hT.subset (hK hc)) he.1.symm) he.2).elim
          · exact ⟨c,hc,Or.inr ⟨hab.trans he.1,he.2.trans hbetter⟩⟩
      · exact hd e (mem_erase.mpr ⟨hea,he⟩) hen
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact eraseWorse b a hb' ha hab.symm hlt
    · exact eraseWorse a b ha hb' hab hgt

theorem local_bipartite_list_coloring (E : Finset (V × V)) (L : V × V → Finset ℕ)
    (h : ∀ e ∈ E, max (left E e.1).card (right E e.2).card ≤ (L e).card) :
    ∃ c : V × V → ℕ, (∀ e ∈ E, c e ∈ L e) ∧
      (∀ a ∈ E, ∀ b ∈ E, a ≠ b → (a.1 = b.1 ∨ a.2 = b.2) → c a ≠ c b) := by
  classical
  obtain ⟨r,hr,hs,hd⟩ := exists_good_rank E
  let A := {a // a ∈ E}
  let edge (a b : A) := sees r a.val b.val
  letI : DecidableRel edge := fun a b => inferInstanceAs (Decidable (sees r a.val b.val))
  have kernel (S : Finset A) : ∃ K, IsKernel edge S K := by
    let T := S.map ⟨Subtype.val,Subtype.val_injective⟩
    have hTE : T ⊆ E := by
      intro a ha
      obtain ⟨a,_,rfl⟩ := mem_map.mp ha
      exact a.property
    obtain ⟨K,hKT,hi,hh⟩ := sees_kernels r E hr hs T hTE
    let U := S.filter fun a => a.val ∈ K
    refine ⟨U,filter_subset _ _,?_,?_⟩
    · intro a ha b hb
      exact hi _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2
    · intro a ha hn
      have haT : a.val ∈ T := mem_map.mpr ⟨a,ha,rfl⟩
      have han : a.val ∉ K := fun h => hn (mem_filter.mpr ⟨ha,h⟩)
      obtain ⟨b,hb,hsee⟩ := hh _ haT han
      obtain ⟨b,hbS,rfl⟩ := mem_map.mp (hKT hb)
      exact ⟨b,mem_filter.mpr ⟨hbS,hb⟩,hsee⟩
  have enough : ∀ a ∈ (univ : Finset A), ((univ : Finset A).filter (edge a)).card + 1 ≤ (L a.val).card := by
    intro a _
    have he : ((univ : Finset A).filter (edge a)).map ⟨Subtype.val,Subtype.val_injective⟩ =
        E.filter (sees r a.val) := by
      ext b
      constructor
      · intro hb
        obtain ⟨z,hz,he⟩ := mem_map.mp hb
        change z.val = b at he
        have hEdge : edge a z := (mem_filter.mp hz).2
        rw [← he]
        exact mem_filter.mpr ⟨z.property,hEdge⟩
      · intro hb
        obtain ⟨hbE,hbs⟩ := mem_filter.mp hb
        exact mem_map.mpr ⟨⟨b,hbE⟩,mem_filter.mpr ⟨mem_univ _,hbs⟩,rfl⟩
    have hdeg := (hd _ a.property).trans_le (h _ a.property)
    rw [← he,card_map] at hdeg
    exact hdeg
  obtain ⟨c,hc,hsep⟩ := colorFromKernels edge kernel Finset.univ (fun a => L a.val) enough
  let out (a : V × V) := if ha : a ∈ E then c ⟨a,ha⟩ else 0
  refine ⟨out,?_,?_⟩
  · intro a ha
    simpa [out,ha] using hc ⟨a,ha⟩ (mem_univ _)
  · intro a ha b hb hn hadj
    have hrn : r a ≠ r b := fun he => hn (hadj.elim (fun hh => hr _ ha _ hb hh he) (fun hh => hs _ ha _ hb hh he))
    have hor : sees r a b ∨ sees r b a := by
      rcases lt_or_gt_of_ne hrn with hlt | hgt <;> rcases hadj with ha' | hb'
      · exact Or.inl (Or.inl ⟨ha',hlt⟩)
      · exact Or.inr (Or.inr ⟨hb'.symm,hlt⟩)
      · exact Or.inr (Or.inl ⟨ha'.symm,hgt⟩)
      · exact Or.inl (Or.inr ⟨hb',hgt⟩)
    rcases hor with he | he
    · simpa [out,ha,hb] using hsep ⟨a,ha⟩ (mem_univ _) ⟨b,hb⟩ (mem_univ _) he
    · simpa [out,ha,hb] using (hsep ⟨b,hb⟩ (mem_univ _) ⟨a,ha⟩ (mem_univ _) he).symm

end CrowdSharpLocalList

#print axioms CrowdSharpLocalList.local_bipartite_list_coloring

namespace CrowdSharpLocalList

open Finset

variable {V : Type} [DecidableEq V]

def incident (E : Finset (V × V)) (x : V) := E.filter (fun e => e.1 = x ∨ e.2 = x)

def interior (E : Finset (V × V)) (side : V → Bool) := E.filter (fun e => side e.1 = side e.2)
def crossing (E : Finset (V × V)) (side : V → Bool) := E.filter (fun e => side e.1 ≠ side e.2)

theorem interior_crossing_degrees (E : Finset (V × V)) (s : V → Bool) (x : V) :
    (incident (interior E s) x).card + (incident (crossing E s) x).card = (incident E x).card := by
  unfold incident interior crossing
  simpa only [filter_filter,and_comm] using
    (card_filter_add_card_filter_not (s := E.filter (fun e => e.1 = x ∨ e.2 = x))
      (p := fun e => s e.1 = s e.2))

theorem exists_balanced_cut [Fintype V] (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2) :
    ∃ s : V → Bool, ∀ x, (incident (interior E s) x).card ≤ (incident (crossing E s) x).card := by
  classical
  obtain ⟨s,_,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (V → Bool))
    (fun s => (interior E s).card) ⟨fun _ => false,Finset.mem_univ _⟩
  refine ⟨s,?_⟩
  intro x
  let t (v : V) : Bool := if v = x then !(s v) else s v
  have hc (e : V × V) (h : e ∈ E) (hi : e.1 = x ∨ e.2 = x) :
      (t e.1 = t e.2) ↔ s e.1 ≠ s e.2 := by
    have hn := hloop e h
    rcases hi with hi | hi
    · have hn' : e.2 ≠ x := fun he => hn (hi.trans he.symm)
      simp only [t,hi,ite_true,hn',ite_false]
      cases s x <;> cases s e.2 <;> decide
    · have hn' : e.1 ≠ x := fun he => hn (he.trans hi.symm)
      simp only [t,hi,ite_true,hn',ite_false]
      cases s x <;> cases s e.1 <;> decide
  have hi : incident (interior E t) x = incident (crossing E s) x := by
    ext e
    simp only [incident,interior,crossing,mem_filter]
    constructor
    · rintro ⟨⟨he,hs⟩,hh⟩
      exact ⟨⟨he,(hc _ he hh).mp hs⟩,hh⟩
    · rintro ⟨⟨he,hs⟩,hh⟩
      exact ⟨⟨he,(hc _ he hh).mpr hs⟩,hh⟩
  let away (q : V → Bool) := (interior E q).filter (fun e => ¬ (e.1 = x ∨ e.2 = x))
  have ha : away t = away s := by
    ext e
    simp only [away,interior,mem_filter,not_or]
    by_cases h1 : e.1 = x <;> by_cases h2 : e.2 = x <;> simp [t,h1,h2]
  have hc' (q : V → Bool) : (incident (interior E q) x).card + (away q).card = (interior E q).card :=
    card_filter_add_card_filter_not (s := interior E q) _
  have hs' := hc' s
  have ht' := hc' t
  have hm := hmin t (mem_univ _)
  rw [hi,ha] at ht'
  omega

end CrowdSharpLocalList

#print axioms CrowdSharpLocalList.exists_balanced_cut

namespace CrowdSharpLocalList

open Finset

variable {V : Type} [DecidableEq V]

def touch (a b : V × V) : Prop :=
  (b.1 = a.1 ∨ b.2 = a.1) ∨ (b.1 = a.2 ∨ b.2 = a.2)

instance : DecidableRel (touch (V := V)) := fun a b => by unfold touch; infer_instance

theorem touch_comm (a b : V × V) : touch a b ↔ touch b a := by
  unfold touch
  simp only [eq_comm]
  tauto

def ListEdgeColoring (E : Finset (V × V)) (L : V × V → Finset ℕ) (c : V × V → ℕ) : Prop :=
  (∀ a ∈ E, c a ∈ L a) ∧ ∀ a ∈ E, ∀ b ∈ E, a ≠ b → touch a b → c a ≠ c b

theorem greedy_list_edges (E : Finset (V × V)) (L : V × V → Finset ℕ)
    (hL : ∀ a ∈ E, ((E.erase a).filter (touch a)).card < (L a).card) :
    ∃ c, ListEdgeColoring E L c := by
  classical
  revert hL
  refine Finset.induction_on E (fun _ => ⟨fun _ => 0, by simp [ListEdgeColoring]⟩) ?_
  intro a E ha ih hL
  have hE (b : V × V) (hb : b ∈ E) : ((E.erase b).filter (touch b)).card < (L b).card := by
    apply lt_of_le_of_lt (card_le_card ?_) (hL _ (mem_insert_of_mem hb))
    exact filter_subset_filter _ (erase_subset_erase _ (subset_insert _ _))
  obtain ⟨c,hc,hp⟩ := ih hE
  let forbidden := (E.filter (touch a)).image c
  have hF := card_image_le (s := E.filter (touch a)) (f := c)
  have hb := hL _ (mem_insert_self a E)
  rw [erase_insert ha] at hb
  obtain ⟨k,hk,hn⟩ := exists_mem_notMem_of_card_lt_card (hF.trans_lt hb)
  have notA (b) (hb : b ∈ E) : b ≠ a := fun he => ha (he ▸ hb)
  let d (b : V × V) := if b = a then k else c b
  refine ⟨d,?_,?_⟩
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · simpa [d] using hk
    · simpa [d,notA b hb] using hc b hb
  · intro b hb q hq hne ht
    rcases mem_insert.mp hb with rfl | hb
    · have hqE := (mem_insert.mp hq).resolve_left hne.symm
      have hkn : k ≠ c q := fun he => hn (mem_image.mpr ⟨q,mem_filter.mpr ⟨hqE,ht⟩,he.symm⟩)
      simpa [d,hne.symm] using hkn
    · rcases mem_insert.mp hq with hqa | hqE
      · subst q
        have hkn : c b ≠ k := fun he => hn (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,(touch_comm _ _).mp ht⟩,he⟩)
        simpa [d,hne] using hkn
      · simpa [d,notA b hb,notA q hqE] using hp b hb q hqE hne ht

theorem touch_card_le (E : Finset (V × V)) (a : V × V) :
    (E.filter (touch a)).card ≤ (incident E a.1).card + (incident E a.2).card := by
  have he : E.filter (touch a) = incident E a.1 ∪ incident E a.2 := by
    ext b
    simp only [touch,incident,mem_filter,mem_union]
    tauto
  rw [he]
  exact card_union_le _ _

theorem greedy_list_edges_of_incidence (E : Finset (V × V)) (L : V × V → Finset ℕ)
    (hL : ∀ a ∈ E, (incident E a.1).card + (incident E a.2).card ≤ (L a).card) :
    ∃ c, ListEdgeColoring E L c := by
  apply greedy_list_edges
  intro a ha
  have hh : (E.erase a).filter (touch a) = (E.filter (touch a)).erase a := by
    ext b
    simp only [mem_filter,mem_erase]
    tauto
  have ht : a ∈ E.filter (touch a) := mem_filter.mpr ⟨ha,Or.inl (Or.inl rfl)⟩
  rw [hh]
  exact (card_erase_lt_of_mem ht).trans_le ((touch_card_le E a).trans (hL a ha))

end CrowdSharpLocalList

#print axioms CrowdSharpLocalList.greedy_list_edges_of_incidence

namespace CrowdSharpLocalList

open Finset

variable {V : Type} [DecidableEq V] [LinearOrder V]

theorem crossing_list_edges (X : Finset (V × V)) (s : V → Bool) (L : V × V → Finset ℕ)
    (hord : ∀ e ∈ X, e.1 < e.2) (hcross : ∀ e ∈ X, s e.1 ≠ s e.2)
    (hL : ∀ e ∈ X, max (incident X e.1).card (incident X e.2).card ≤ (L e).card) :
    ∃ c, ListEdgeColoring X L c := by
  classical
  let align (e : V × V) := if s e.1 then e.swap else e
  let order (e : V × V) := if e.1 < e.2 then e else e.swap
  have hi (e) (he : e ∈ X) : order (align e) = e := by
    have ht := hord e he
    by_cases hs : s e.1 = true
    · simpa [align,order,hs,not_lt_of_ge ht.le]
    · simpa [align,order,hs,ht]
  have hinj : Set.InjOn align X := by
    intro a ha b hb he
    rw [← hi a ha, ← hi b hb, he]
  let Y := X.image align
  have hside (e : V × V) (he : e ∈ X) : s (align e).1 = false ∧ s (align e).2 = true := by
    have hc := hcross e he
    by_cases h : s e.1 = true
    · have he' : s e.2 = false := Bool.eq_false_iff.mpr (fun h' => hc (h.trans h'.symm))
      simp [align,h,he']
    · have h' : s e.1 = false := Bool.eq_false_iff.mpr h
      have he' : s e.2 = true := by
        cases hv : s e.2
        · exact (hc (h'.trans hv.symm)).elim
        · rfl
      simp [align,h,he']
  have htouch (a b : V × V) : touch a b ↔ touch (align a) (align b) := by
    unfold align
    split_ifs <;> simp only [touch,Prod.fst_swap,Prod.snd_swap] <;> tauto
  have hcounts (p : (V × V) → V) (hp : p = Prod.fst ∨ p = Prod.snd) (v : V) :
      (Y.filter (fun e => p e = v)).card ≤ (incident X v).card := by
    refine (card_le_card (t := (incident X v).image align) ?_).trans card_image_le
    intro a ha
    obtain ⟨haY,hpa⟩ := mem_filter.mp ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp haY
    refine mem_image.mpr ⟨e, mem_filter.mpr ⟨he,?_⟩,rfl⟩
    rcases hp with rfl | rfl <;> unfold align at hpa <;> split_ifs at hpa
    · exact Or.inr hpa
    · exact Or.inl hpa
    · exact Or.inl hpa
    · exact Or.inr hpa
  obtain ⟨c,hc,hd⟩ := local_bipartite_list_coloring Y (fun a => L (order a)) (by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    rw [hi e he]
    have h := hL e he
    have hl := hcounts Prod.fst (.inl rfl) (align e).1
    have hr := hcounts Prod.snd (.inr rfl) (align e).2
    change (left Y (align e).1).card ≤ _ at hl
    change (right Y (align e).2).card ≤ _ at hr
    apply max_le
    · refine hl.trans ?_
      unfold align
      split_ifs
      · exact (le_max_right _ _).trans h
      · exact (le_max_left _ _).trans h
    · refine hr.trans ?_
      unfold align
      split_ifs
      · exact (le_max_left _ _).trans h
      · exact (le_max_right _ _).trans h)
  refine ⟨c ∘ align,?_,?_⟩
  · intro e he
    simpa [hi e he] using hc _ (mem_image.mpr ⟨e,he,rfl⟩)
  · intro a ha b hb hne h
    have hns : align a ≠ align b := fun he => hne (hinj ha hb he)
    apply hd _ (mem_image.mpr ⟨a,ha,rfl⟩) _ (mem_image.mpr ⟨b,hb,rfl⟩) hns
    have ha' := hside a ha
    have hb' := hside b hb
    have hab := (htouch a b).mp h
    have h1 : (align b).1 ≠ (align a).2 := by
      intro he
      rw [he,ha'.2] at hb'
      simp at hb'
    have h2 : (align b).2 ≠ (align a).1 := by
      intro he
      rw [he,ha'.1] at hb'
      simp at hb'
    unfold touch at hab
    rcases hab with (h | h) | (h | h)
    · exact .inl h.symm
    · exact (h2 h).elim
    · exact (h1 h).elim
    · exact .inr h.symm

theorem shannon_list_edges [Fintype V] (E : Finset (V × V)) (L : V × V → Finset ℕ)
    (Δ : ℕ) (hord : ∀ e ∈ E, e.1 < e.2)
    (hdegree : ∀ v, (incident E v).card ≤ Δ)
    (hL : ∀ e ∈ E, (3 * Δ) / 2 ≤ (L e).card) :
    ∃ c, ListEdgeColoring E L c := by
  classical
  obtain ⟨s,hs⟩ := exists_balanced_cut E (fun e he => (hord e he).ne)
  let H := interior E s
  let X := crossing E s
  have hH : H ⊆ E := filter_subset _ _
  have hX : X ⊆ E := filter_subset _ _
  have hHd (x) : (incident H x).card ≤ Δ / 2 := by
    have hh := hs x
    have hy := interior_crossing_degrees E s x
    have hd := hdegree x
    change (incident H x).card ≤ (incident X x).card at hh
    change (incident H x).card + (incident X x).card = (incident E x).card at hy
    omega
  obtain ⟨cH,hcH,hdH⟩ := greedy_list_edges_of_incidence H L (by
    intro a ha
    have h1 := hHd a.1
    have h2 := hHd a.2
    have hh := hL a (hH ha)
    omega)
  let forbidden (a : V × V) := (H.filter (touch a)).image cH
  have hf (a) : (forbidden a).card ≤ (incident H a.1).card + (incident H a.2).card :=
    card_image_le.trans (touch_card_le H a)
  obtain ⟨cX,hcX,hdX⟩ := crossing_list_edges X s (fun a => L a \ forbidden a)
    (fun a ha => hord a (hX ha)) (fun a ha => (mem_filter.mp ha).2) (by
      intro a ha
      have h1 := hHd a.1
      have h2 := hHd a.2
      have h3 := hdegree a.1
      have h4 := hdegree a.2
      have hs1 := interior_crossing_degrees E s a.1
      have hs2 := interior_crossing_degrees E s a.2
      change (incident H a.1).card + (incident X a.1).card = (incident E a.1).card at hs1
      change (incident H a.2).card + (incident X a.2).card = (incident E a.2).card at hs2
      have hL' := hL a (hX ha)
      have hf' := hf a
      have hi : (L a).card ≤ (L a \ forbidden a).card + (forbidden a).card :=
        card_le_card_sdiff_add_card
      omega)
  have inX (a) (ha : a ∈ E) (hn : a ∉ H) : a ∈ X := by
    have hne : s a.1 ≠ s a.2 := fun he => hn (mem_filter.mpr ⟨ha,he⟩)
    exact mem_filter.mpr ⟨ha,hne⟩
  let c (a : V × V) := if a ∈ H then cH a else cX a
  refine ⟨c,?_,?_⟩
  · intro a ha
    by_cases hh : a ∈ H
    · simpa [c,hh] using hcH a hh
    · simpa [c,hh] using (mem_sdiff.mp (hcX a (inX a ha hh))).1
  · intro a ha b hb hne htouch
    by_cases hHa : a ∈ H <;> by_cases hHb : b ∈ H
    · simpa [c,hHa,hHb] using hdH a hHa b hHb hne htouch
    · have hf' := (mem_sdiff.mp (hcX b (inX b hb hHb))).2
      have h : cH a ≠ cX b := fun he => hf' (mem_image.mpr
        ⟨a,mem_filter.mpr ⟨hHa,(touch_comm _ _).mp htouch⟩,he⟩)
      simpa [c,hHa,hHb] using h
    · have hf' := (mem_sdiff.mp (hcX a (inX a ha hHa))).2
      have h : cX a ≠ cH b := fun he => hf' (mem_image.mpr
        ⟨b,mem_filter.mpr ⟨hHb,htouch⟩,he.symm⟩)
      simpa [c,hHa,hHb] using h
    · simpa [c,hHa,hHb] using hdX a (inX a ha hHa) b (inX b hb hHb) hne htouch

end CrowdSharpLocalList

#print axioms CrowdSharpLocalList.shannon_list_edges


open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Simple-Graph List Chromatic Index Degree Multiplier (χ'_ℓ(G) ≤ C · Δ + 1) (`list-edge-coloring-degree-mult`):
    Multiplier C in χ'_ℓ(G) ≤ C · Δ(G) + 1 across all finite simple graphs. -/
def ListEdgeColoringDegreeMultBound (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (n Delta K : ℕ) (adj : Fin n → Fin n → Bool) (L : Fin n → Fin n → Finset ℕ),
    1 ≤ Delta → C * (Delta : ℝ) + 1 ≤ (K : ℝ) →
    (∀ u : Fin n, adj u u = false ∧ ((Finset.univ.filter (fun v : Fin n => adj u v = true)).card) ≤ Delta) →
    (∀ u v : Fin n, adj u v = adj v u ∧ L u v = L v u) →
    (∀ u v : Fin n, adj u v = true → K ≤ (L u v).card) →
    ∃ c : Fin n → Fin n → ℕ,
      (∀ u v, adj u v = true → c u v = c v u ∧ c u v ∈ L u v) ∧
      (∀ u v w, adj u v = true → adj u w = true → v ≠ w → c u v ≠ c u w)

theorem target_bound : ListEdgeColoringDegreeMultBound (3 / 2) := by
  classical
  refine ⟨by norm_num, ?_⟩
  intro n Δ K adj L _ hK hdeg hsym hL
  let V := Fin n
  let E : Finset (V × V) := Finset.univ.filter (fun e => e.1 < e.2 ∧ adj e.1 e.2 = true)
  let sorted (u v : V) : V × V := if u < v then (u,v) else (v,u)
  have hsort (a : V × V) (ha : a ∈ E) : a.1 < a.2 := (Finset.mem_filter.mp ha).2.1
  have sorted_symm (u v : V) : sorted u v = sorted v u := by
    rcases lt_trichotomy u v with h | h | h
    · simp [sorted,h,not_lt_of_ge h.le]
    · subst v
      rfl
    · simp [sorted,h,not_lt_of_ge h.le]
  have hm (u v : V) (h : adj u v = true) : sorted u v ∈ E := by
    have hn : u ≠ v := by
      intro he
      subst v
      rw [(hdeg u).1] at h
      cases h
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · simp [sorted,E,hlt,h]
    · have ha : adj v u = true := (hsym v u).1.trans h
      simpa [sorted,E,not_lt_of_ge hgt.le,hgt,ha]
  have hlist (u v : V) : L (sorted u v).1 (sorted u v).2 = L u v := by
    unfold sorted
    split_ifs
    · rfl
    · exact (hsym v u).2
  have hd (u : V) : (CrowdSharpLocalList.incident E u).card ≤ Δ := by
    let I := CrowdSharpLocalList.incident E u
    let other (a : V × V) := if a.1 = u then a.2 else a.1
    have hrestore (a) (ha : a ∈ I) : sorted u (other a) = a := by
      obtain ⟨haE,hu⟩ := Finset.mem_filter.mp ha
      have hh := hsort a haE
      rcases hu with h1 | h2
      · have ht : u < a.2 := h1 ▸ hh
        rw [show sorted u (other a) = (u,a.2) by simp [other,h1,sorted,ht]]
        exact Prod.ext h1.symm rfl
      · have ht : a.1 < u := h2 ▸ hh
        rw [show sorted u (other a) = (a.1,u) by simp [other,ne_of_lt ht,sorted,not_lt_of_ge ht.le]]
        exact Prod.ext rfl h2.symm
    have hi : Set.InjOn other I := by
      intro a ha b hb he
      rw [← hrestore a ha,← hrestore b hb,he]
    have hb : I.image other ⊆ Finset.univ.filter (fun v : V => adj u v = true) := by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨haE,hu⟩ := Finset.mem_filter.mp ha
      have hadj := (Finset.mem_filter.mp haE).2.2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases hu with h1 | h2
      · simpa [other,h1] using hadj
      · have ht : a.1 < u := h2 ▸ hsort a haE
        have hr : adj u a.1 = true := (hsym u a.1).1.trans (by simpa [h2] using hadj)
        simpa [other,ne_of_lt ht] using hr
    rw [← Finset.card_image_of_injOn hi]
    exact (Finset.card_le_card hb).trans (hdeg u).2
  have hKN : (3 * Δ) / 2 ≤ K := by
    have hKR : (3 * Δ : ℕ) ≤ 2 * K := by
      have hh : ((3 * Δ : ℕ) : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hh
    omega
  obtain ⟨f,hf,hp⟩ := CrowdSharpLocalList.shannon_list_edges E (fun e => L e.1 e.2)
    Δ hsort hd (fun e he => hKN.trans (hL _ _ (Finset.mem_filter.mp he).2.2))
  refine ⟨fun u v => f (sorted u v),?_,?_⟩
  · intro u v h
    exact ⟨congrArg f (sorted_symm u v),hlist u v ▸ hf _ (hm u v h)⟩
  · intro u v w huv huw hne
    have hv (a : V) : (sorted u a).1 = u ∨ (sorted u a).2 = u := by
      unfold sorted
      split_ifs <;> simp
    have recover (a : V) (hna : a ≠ u) :
        (if (sorted u a).1 = u then (sorted u a).2 else (sorted u a).1) = a := by
      by_cases h : u < a <;> simp [sorted,h,hna]
    apply hp _ (hm u v huv) _ (hm u w huw)
    · intro he
      have hvu : v ≠ u := by
        intro h
        subst v
        simp [(hdeg u).1] at huv
      have hwu : w ≠ u := by
        intro h
        subst w
        simp [(hdeg u).1] at huw
      have hh := congrArg (fun e : V × V => if e.1 = u then e.2 else e.1) he
      exact hne ((recover v hvu).symm.trans (hh.trans (recover w hwu)))
    · unfold CrowdSharpLocalList.touch
      rcases hv v with ha | ha
      · exact Or.inl (by simpa only [ha] using hv w)
      · exact Or.inr (by simpa only [ha] using hv w)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
