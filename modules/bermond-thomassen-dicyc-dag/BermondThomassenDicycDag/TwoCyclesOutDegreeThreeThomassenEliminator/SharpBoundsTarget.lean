import BermondThomassenDicycDag.Specs
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open scoped Classical

namespace BermondThomassenDicycDag.TwoCyclesOutDegreeThreeThomassenEliminator

open BermondThomassenDicycDag.Specs

private theorem k1_outdeg1_dicycle_ok : BermondThomassenDicycDag.Specs.SingleCycleOutDegreeOneEliminatorSpec := by
  intro n D hn hloop hdeg
  classical
  have hex (u : Fin n) : ∃ v, D u v := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (hdeg u)
    exact ⟨v,(Finset.mem_filter.mp hv).2⟩
  let f (u : Fin n) := Classical.choose (hex u)
  have hf (u : Fin n) : D u (f u) := Classical.choose_spec (hex u)
  let x : Fin n := ⟨0, by omega⟩
  let g (i : Fin (n+1)) := (f^[i.val]) x
  have hnot : ¬ Function.Injective g := by
    intro h
    have hc := Fintype.card_le_of_injective g h
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨i,j,he,hne⟩ : ∃ i j, g i = g j ∧ i ≠ j := by
    by_contra! hh
    exact hnot (fun _ _ h => hh _ _ h)
  have hper (i j : Fin (n+1)) (hij : i < j) (he : g i = g j) :
      ∃ z, z ∈ Function.periodicPts f := by
    refine ⟨g i, Function.mk_mem_periodicPts (n := j.val-i.val) (by omega) ?_⟩
    change (f^[j.val-i.val]) ((f^[i.val]) x) = g i
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Fin.le_iff_val_le_val.mp hij.le)]
    exact he.symm
  obtain ⟨z,hz⟩ : ∃ z, z ∈ Function.periodicPts f := by
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact hper i j hh he
    · exact hper j i hh he.symm
  let m := Function.minimalPeriod f z
  have hm : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hz
  have hm2 : 2 ≤ m := by
    by_contra! hm'
    have h1 : m = 1 := by omega
    have hfix : f z = z := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
    have hr := hf z
    rw [hfix] at hr
    exact hloop z hr
  let c (i : Fin m) := (f^[i.val]) z
  refine ⟨fun _ => Finset.univ.image c, ?_, ?_⟩
  · intro _
    refine ⟨m, c, hm2, ?_, rfl, ?_⟩
    · intro i j h
      exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt h)
    · intro j
      refine ⟨⟨(j.val+1)%m, Nat.mod_lt _ hm⟩, rfl, ?_⟩
      change D ((f^[j.val]) z) ((f^[(j.val+1)%m]) z)
      rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
      exact hf _
  · intro i j h
    exact (h (Subsingleton.elim i j)).elim

theorem cycle_image {m n : ℕ} {D : Fin n → Fin n → Prop} {g : Fin m → Fin n}
    (hg : Function.Injective g) {S : Finset (Fin m)}
    (h : isDirectedCycleIn (fun u v => D (g u) (g v)) S) : isDirectedCycleIn D (S.image g) := by
  obtain ⟨a, c, ha, hi, rfl, hstep⟩ := h
  refine ⟨a, g ∘ c, ha, hg.comp hi, ?_, hstep⟩
  rw [Finset.image_image]

theorem cycle_reversal {n : ℕ} {D : Fin n → Fin n → Prop} {S : Finset (Fin n)}
    (h : isDirectedCycleIn (fun u v => D v u) S) : isDirectedCycleIn D S := by
  obtain ⟨m, c, hm, hi, hS, hstep⟩ := h
  let r (i : Fin m) := c i.rev
  refine ⟨m, r, hm, hi.comp Fin.rev_injective, ?_, ?_⟩
  · rw [hS]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.rev, by simp [r]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.rev, by simp [r]⟩
  · intro i
    let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hijd : ((j.rev).val + 1) % m = (i.rev).val := by
      change ((m - (((i.val + 1) % m) + 1)) + 1) % m = m - (i.val + 1)
      have hi := i.isLt
      by_cases h : i.val + 1 = m
      · rw [h, Nat.mod_self, zero_add, show m - 1 + 1 = m by omega, Nat.mod_self]
        omega
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m),
          Nat.mod_eq_of_lt (by omega : m - (i.val + 1 + 1) + 1 < m)]
        omega
    obtain ⟨a, ha, hadj⟩ := hstep j.rev
    have he : a = i.rev := Fin.ext (ha.trans hijd)
    rw [he] at hadj
    exact ⟨j, rfl, hadj⟩

theorem exists_cycle_in_closed_region {n : ℕ} (D : Fin n → Fin n → Prop)
    (hloop : ∀ u, ¬ D u u) (S : Finset (Fin n)) (hS : S.Nonempty)
    (hne : ∀ x ∈ S, ∃ y ∈ S, D x y) :
    ∃ C : Finset (Fin n), C ⊆ S ∧ isDirectedCycleIn D C := by
  classical
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let f (j : Fin S.card) : Fin n := (e.symm j).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hfS (j : Fin S.card) : f j ∈ S := (e.symm j).property
  let R (a b : Fin S.card) := D (f a) (f b)
  have hR (a : Fin S.card) : 1 ≤ (Finset.univ.filter (R a)).card := by
    obtain ⟨y, hy, hadj⟩ := hne (f a) (hfS a)
    apply Finset.card_pos.mpr
    refine ⟨e ⟨y, hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [R, f] using hadj
  obtain ⟨C, hC, _⟩ := k1_outdeg1_dicycle_ok S.card
    R (Finset.card_pos.mpr hS) (fun u => hloop (f u)) hR
  exact ⟨(C 0).image f, fun x hx => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact hfS j, cycle_image hf (hC 0)⟩

theorem exists_cycle_of_internal_predecessors {n : ℕ} (D : Fin n → Fin n → Prop)
    (hloop : ∀ u, ¬ D u u) (S : Finset (Fin n)) (hS : S.Nonempty)
    (hne : ∀ x ∈ S, ∃ y ∈ S, D y x) :
    ∃ C : Finset (Fin n), C ⊆ S ∧ isDirectedCycleIn D C := by
  obtain ⟨C, hC, hc⟩ := exists_cycle_in_closed_region (fun u v => D v u) hloop S hS hne
  exact ⟨C, hC, cycle_reversal hc⟩

def ArcDominated {n : ℕ} (D : Fin n → Fin n → Prop) : Prop :=
  ∀ u v, D u v → ∃ z, D z u ∧ D z v

/-- The acyclic-region case of the arc-domination argument. An incoming boundary arc gives a
nonempty exterior region to which the internal-predecessor criterion applies. -/
private theorem bidirected_pair_is_cycle {n : ℕ} {D : Fin n → Fin n → Prop}
    {u v : Fin n} (hne : u ≠ v) (huv : D u v) (hvu : D v u) :
    isDirectedCycleIn D {u, v} := by
  let c : Fin 2 → Fin n := ![u, v]
  refine ⟨2, c, by decide, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [c]
  · ext x
    simp [c, Fin.exists_fin_two, eq_comm]
  · intro i
    fin_cases i
    · exact ⟨1, rfl, huv⟩
    · exact ⟨0, rfl, hvu⟩

def TwoCyclePacking {n : ℕ} (D : Fin n → Fin n → Prop) : Prop :=
  ∃ C : Fin 2 → Finset (Fin n),
    (∀ i, isDirectedCycleIn D (C i)) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j))

theorem cycle_in_inneighborhood_of_arc_dominated {n : ℕ} (D : Fin n → Fin n → Prop)
    (hloop : ∀ u, ¬ D u u) (hdom : ArcDominated D) (v : Fin n) (hin : ∃ x, D x v) :
    ∃ C : Finset (Fin n), isDirectedCycleIn D C ∧ ∀ x ∈ C, D x v := by
  classical
  let N := Finset.univ.filter (fun x => D x v)
  have hN : N.Nonempty := by
    obtain ⟨x, hx⟩ := hin
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hp (x : Fin n) (hx : x ∈ N) : ∃ y ∈ N, D y x := by
    obtain ⟨y, hyx, hyv⟩ := hdom x v (Finset.mem_filter.mp hx).2
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv⟩, hyx⟩
  obtain ⟨C, hc, hC⟩ := exists_cycle_of_internal_predecessors D hloop N hN hp
  exact ⟨C, hC, fun x hx => (Finset.mem_filter.mp (hc hx)).2⟩

def ContractArcInto {n : ℕ} (D : Fin n → Fin n → Prop) (s t : Fin n) (a b : Fin n) : Prop :=
  D a b ∨ (b = t ∧ D a s)

theorem lift_cycle_after_contracting_arc {n : ℕ} (D : Fin n → Fin n → Prop)
    (s t : Fin n) (hst : D s t) (C : Finset (Fin n)) (hs : s ∉ C)
    (hC : isDirectedCycleIn (ContractArcInto D s t) C) :
    ∃ B : Finset (Fin n), isDirectedCycleIn D B ∧ C ⊆ B ∧ B ⊆ insert s C ∧ (s ∈ B → t ∈ C) := by
  classical
  obtain ⟨m, c, hm, hc, hcs, hstep⟩ := hC
  let : NeZero m := ⟨by omega⟩
  have val_succ (i : Fin m) : (i + 1).val = (i.val + 1) % m := by
    rw [Fin.val_add]
    change (i.val + 1 % m) % m = _
    rw [Nat.add_mod_mod]
  have hc_mem (i : Fin m) : c i ∈ C := hcs.symm ▸ Finset.mem_image_of_mem c (Finset.mem_univ i)
  have hstep' (i : Fin m) : ContractArcInto D s t (c i) (c (i + 1)) := by
    obtain ⟨j, hj, h⟩ := hstep i
    rwa [show j = i + 1 from Fin.ext (hj.trans (val_succ i).symm)] at h
  have old_cycle (f : Fin m → Fin n) (hf : Function.Injective f)
      (hfs : C = Finset.univ.image f) (h : ∀ i, D (f i) (f (i + 1))) :
      ∃ B : Finset (Fin n), isDirectedCycleIn D B ∧ C ⊆ B ∧ B ⊆ insert s C ∧ (s ∈ B → t ∈ C) :=
    ⟨C, ⟨m, f, hm, hf, hfs, fun i => ⟨i + 1, val_succ i, h i⟩⟩, (fun _ hz => hz),
      Finset.subset_insert _ _, fun h => (hs h).elim⟩
  by_cases ht : t ∈ C
  · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hcs ▸ ht)
    let f (i : Fin m) := c (i + k)
    have hf : Function.Injective f := fun i j h => add_right_cancel (hc h)
    have hf₀ : f 0 = t := by simpa [f] using hk
    have hfs : C = Finset.univ.image f := by
      rw [hcs]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i - k, by simp [f]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i + k, rfl⟩
    have hf_mem (i : Fin m) : f i ∈ C := hc_mem _
    have hfstep (i : Fin m) : ContractArcInto D s t (f i) (f (i + 1)) := by
      change ContractArcInto D s t (c (i + k)) (c (i + 1 + k))
      rw [add_right_comm]
      exact hstep' (i + k)
    let last : Fin m := ⟨m - 1, by omega⟩
    have hlast : last + 1 = 0 := by
      apply Fin.ext
      rw [val_succ]
      change (m - 1 + 1) % m = 0
      rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    have daytime (i : Fin m) (hi : i ≠ last) : D (f i) (f (i + 1)) := by
      rcases hfstep i with h | ⟨h, _⟩
      · exact h
      · have heq := hf (h.trans hf₀.symm)
        exact (hi (add_right_cancel (heq.trans hlast.symm))).elim
    have hwrap : D (f last) (f 0) ∨ D (f last) s := by
      have hh := hfstep last
      rw [hlast] at hh
      exact hh.imp id And.right
    rcases hwrap with h | h
    · apply old_cycle f hf hfs
      intro i
      by_cases hi : i = last
      · subst i
        rwa [hlast]
      · exact daytime i hi
    · let d : Fin (m + 1) → Fin n := Fin.lastCases s f
      have hdi : Function.Injective d := by
        intro i j h
        refine Fin.lastCases (motive := fun i => ∀ j, d i = d j → i = j) ?_ ?_ i j h
        · intro j
          refine Fin.lastCases (motive := fun j => d (Fin.last m) = d j → Fin.last m = j) ?_ ?_ j
          · exact fun _ => rfl
          · intro j hj
            have he : s = f j := by simpa [d] using hj
            exact (hs (he.symm ▸ hf_mem j)).elim
        · intro i j
          refine Fin.lastCases (motive := fun j => d i.castSucc = d j → i.castSucc = j) ?_ ?_ j
          · intro hj
            have he : f i = s := by simpa [d] using hj
            exact (hs (he ▸ hf_mem i)).elim
          · intro j hj
            exact congrArg Fin.castSucc (hf (by simpa [d] using hj))
      have hd_im : Finset.univ.image d = insert s C := by
        rw [hfs]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨i, rfl⟩
          exact Fin.lastCases (motive := fun i => d i = s ∨ ∃ j, f j = d i)
            (Or.inl (by simp [d])) (fun i => Or.inr ⟨i, by simp [d]⟩) i
        · rintro (rfl | ⟨i, rfl⟩)
          · exact ⟨Fin.last m, by simp [d]⟩
          · exact ⟨i.castSucc, by simp [d]⟩
      refine ⟨insert s C, ⟨m + 1, d, by omega, hdi, hd_im.symm, ?_⟩, Finset.subset_insert _ _, (fun _ hz => hz),
        fun _ => ht⟩
      intro i
      refine Fin.lastCases (motive := fun i => ∃ j, j.val = (i.val + 1) % (m + 1) ∧ D (d i) (d j)) ?_ ?_ i
      · refine ⟨(0 : Fin m).castSucc, ?_, ?_⟩
        · change 0 = (m + 1) % (m + 1)
          rw [Nat.mod_self]
        · simpa only [d, Fin.lastCases_last, Fin.lastCases_castSucc, hf₀] using hst
      · intro i
        by_cases hi : i = last
        · subst i
          refine ⟨Fin.last m, ?_, ?_⟩
          · change m = (m - 1 + 1) % (m + 1)
            rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
          · simpa [d] using h
        · have hi' : i.val + 1 < m := by
            have hil := i.isLt
            have hn : i.val ≠ m - 1 := fun he => hi (Fin.ext he)
            omega
          refine ⟨(i + 1).castSucc, ?_, ?_⟩
          · change (i + 1).val = (i.val + 1) % (m + 1)
            rw [val_succ, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt (by omega : i.val + 1 < m + 1)]
          · simpa [d] using daytime i hi
  · apply old_cycle c hc hcs
    intro i
    rcases hstep' i with h | ⟨he, _⟩
    · exact h
    · exact (ht (he ▸ hc_mem (i + 1))).elim

theorem smaller_digraph_of_undominated_arc {n : ℕ} (D : Fin n → Fin n → Prop)
    (hloop : ∀ x, ¬ D x x) (hdeg : ∀ x, 3 ≤ (Finset.univ.filter (D x)).card)
    (s t : Fin n) (hst : D s t) (hback : ¬ D t s) (hnotdom : ∀ x, D x s → ¬ D x t) :
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ ∃ Q : Fin m → Fin m → Prop,
      (∀ x, ¬ Q x x) ∧ (∀ x, 3 ≤ (Finset.univ.filter (Q x)).card) ∧
      (TwoCyclePacking Q → TwoCyclePacking D) := by
  classical
  have hst_ne : s ≠ t := fun he => hloop s (he.symm ▸ hst)
  let R := (Finset.univ : Finset (Fin n)).erase s
  have htn : t ∈ R := Finset.mem_erase.mpr ⟨hst_ne.symm, Finset.mem_univ _⟩
  have hcard : R.card < n := by
    dsimp only [R]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hs := s.isLt
    omega
  let e : R ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  let g (i : Fin R.card) : Fin n := (e.symm i).val
  have hg : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  have hg_ne (i : Fin R.card) : g i ≠ s := (Finset.mem_erase.mp (e.symm i).property).1
  let Q (a b : Fin R.card) := ContractArcInto D s t (g a) (g b)
  refine ⟨R.card, Finset.card_pos.mpr ⟨t, htn⟩, hcard, Q, ?_, ?_, ?_⟩
  · intro x h
    rcases h with h | ⟨ht, hts⟩
    · exact hloop (g x) h
    · exact hback (ht ▸ hts)
  · intro i
    let N := Finset.univ.filter (D (g i))
    let f (a : Fin n) := if a = s then t else a
    have hfR (a : Fin n) : f a ∈ R := by
      by_cases he : a = s
      · simpa [f, he] using htn
      · exact Finset.mem_erase.mpr ⟨by simp [f, he], Finset.mem_univ _⟩
    let emb (x : N) := e ⟨f x, hfR x⟩
    have hEmb (x : N) : emb x ∈ Finset.univ.filter (Q i) := by
      have hx : D (g i) x.val := (Finset.mem_filter.mp x.property).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : g (emb x) = f x.val := by simp [g, emb]
      change ContractArcInto D s t (g i) (g (emb x))
      rw [heq]
      by_cases he : x.val = s
      · exact Or.inr ⟨by simp [f, he], he ▸ hx⟩
      · exact Or.inl (by simpa [f, he] using hx)
    have hi : Function.Injective emb := by
      intro a b h
      have hab : f a.val = f b.val := congrArg (fun x : R => x.val) (e.injective h)
      apply Subtype.ext
      by_cases ha : a.val = s <;> by_cases hb : b.val = s
      · exact ha.trans hb.symm
      · have hbt : b.val = t := by simpa [f, ha, hb] using hab.symm
        have hs' : D (g i) s := ha ▸ (Finset.mem_filter.mp a.property).2
        have ht' : D (g i) t := hbt ▸ (Finset.mem_filter.mp b.property).2
        exact (hnotdom (g i) hs' ht').elim
      · have hat : a.val = t := by simpa [f, ha, hb] using hab
        have ht' : D (g i) t := hat ▸ (Finset.mem_filter.mp a.property).2
        have hs' : D (g i) s := hb ▸ (Finset.mem_filter.mp b.property).2
        exact (hnotdom (g i) hs' ht').elim
      · simpa [f, ha, hb] using hab
    apply (hdeg (g i)).trans
    apply Finset.card_le_card_of_injective (f := fun x : N => ⟨emb x, hEmb x⟩)
    intro a b he
    exact hi (congrArg Subtype.val he)
  · rintro ⟨C, hC, hdisj⟩
    let A (i : Fin 2) := (C i).image g
    have hs (i : Fin 2) : s ∉ A i := by
      intro h
      obtain ⟨a, _, he⟩ := Finset.mem_image.mp h
      exact hg_ne a he
    have hA (i : Fin 2) : isDirectedCycleIn (ContractArcInto D s t) (A i) :=
      cycle_image hg (hC i)
    have hex (i : Fin 2) : ∃ B : Finset (Fin n),
        isDirectedCycleIn D B ∧ A i ⊆ B ∧ B ⊆ insert s (A i) ∧ (s ∈ B → t ∈ A i) :=
      lift_cycle_after_contracting_arc D s t hst (A i) (hs i) (hA i)
    choose B hB _ hBin hBt using hex
    have hAd (i j : Fin 2) (hne : i ≠ j) : Disjoint (A i) (A j) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, hf⟩ := Finset.mem_image.mp hy
      have h := hg (he.trans hf.symm)
      exact Finset.disjoint_left.mp (hdisj i j hne) ha (h.symm ▸ hb)
    refine ⟨B, hB, fun i j hne => Finset.disjoint_left.mpr ?_⟩
    intro x hx hy
    by_cases h : x = s
    · subst x
      exact Finset.disjoint_left.mp (hAd i j hne) (hBt i hx) (hBt j hy)
    · exact Finset.disjoint_left.mp (hAd i j hne)
        ((Finset.mem_insert.mp (hBin i hx)).resolve_left h)
        ((Finset.mem_insert.mp (hBin j hy)).resolve_left h)

private theorem packTwo {n : ℕ} {D : Fin n → Fin n → Prop} {A B : Finset (Fin n)}
    (hA : isDirectedCycleIn D A) (hB : isDirectedCycleIn D B) (hd : Disjoint A B) :
    TwoCyclePacking D := by
  let C : Fin 2 → Finset (Fin n) := ![A, B]
  refine ⟨C, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hA
    · exact hB
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [C, hd, hd.symm] at h ⊢

private theorem cyclesAfterShortCycle {n : ℕ} (D : Fin n → Fin n → Prop) (hn : 1 ≤ n)
    (hloop : ∀ u, ¬ D u u) (hdeg : ∀ u, 3 ≤ (Finset.univ.filter (D u)).card)
    (C : Finset (Fin n)) (hC : isDirectedCycleIn D C) (hC2 : C.card ≤ 2) :
    TwoCyclePacking D := by
  classical
  let R := (Finset.univ : Finset (Fin n)) \ C
  have hn3 : 3 ≤ n := by
    have hh := (hdeg ⟨0, by omega⟩).trans (Finset.card_filter_le _ _)
    simpa using hh
  have hR : R.Nonempty := by
    apply Finset.card_pos.mp
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    change R.card + C.card = n at h
    omega
  have hout (x : Fin n) (_hx : x ∈ R) : ∃ y ∈ R, D x y := by
    let N := Finset.univ.filter (D x)
    have hcap : (N ∩ C).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans hC2
    have hcard := Finset.card_sdiff_add_card_inter N C
    have hN : 3 ≤ N.card := hdeg x
    obtain ⟨y, hy⟩ : (N \ C).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hyN, hyC⟩ := Finset.mem_sdiff.mp hy
    exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyC⟩, (Finset.mem_filter.mp hyN).2⟩
  obtain ⟨B, hB, hb⟩ := exists_cycle_in_closed_region D hloop R hR hout
  exact packTwo hC hb (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp (hB hy)).2 hx)

private theorem indegree_of_arc_dominated {n : ℕ} (D : Fin n → Fin n → Prop)
    (hloop : ∀ x, ¬ D x x) (hori : ∀ x y, D x y → ¬ D y x)
    (hout : ∀ x, 3 ≤ (Finset.univ.filter (D x)).card) (hdom : ArcDominated D) (v : Fin n) :
    3 ≤ (Finset.univ.filter (fun x => D x v)).card := by
  classical
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (hout v))
  obtain ⟨a, hav, _⟩ := hdom v w (Finset.mem_filter.mp hw).2
  obtain ⟨b, hba, hbv⟩ := hdom a v hav
  obtain ⟨c, hcb, hcv⟩ := hdom b v hbv
  have hab : a ≠ b := fun he => hloop b (he ▸ hba)
  have hbc : b ≠ c := fun he => hloop c (he ▸ hcb)
  have hac : a ≠ c := fun he => hori b a hba (he.symm ▸ hcb)
  let N := Finset.univ.filter (fun x => D x v)
  have hsub : ({a, b, c} : Finset (Fin n)) ⊆ N := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hav
    · exact hbv
    · exact hcv
  have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
    simp [Finset.card_insert_of_notMem, hab, hbc, hac]
  exact hcard ▸ Finset.card_le_card hsub

private theorem indegree_eq_three {n : ℕ} (D : Fin n → Fin n → Prop)
    (hout : ∀ x, (Finset.univ.filter (D x)).card = 3)
    (hin : ∀ y, 3 ≤ (Finset.univ.filter (fun x => D x y)).card) :
    ∀ y, (Finset.univ.filter (fun x => D x y)).card = 3 := by
  classical
  let degree (y : Fin n) := (Finset.univ.filter (fun x => D x y)).card
  let arc (x y : Fin n) : ℕ := if D x y then 1 else 0
  have hcol (y : Fin n) : (∑ x : Fin n, arc x y) = degree y := by simp [degree, arc]
  have hrow (x : Fin n) : (∑ y : Fin n, arc x y) = 3 := by simpa [arc] using hout x
  have hsum : ∑ y : Fin n, degree y = ∑ _y : Fin n, (3 : ℕ) := by
    rw [← Finset.sum_congr rfl (fun y _ => hcol y), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => hrow x)
  intro y
  change degree y = 3
  by_contra hne
  have hy : 3 < degree y := lt_of_le_of_ne (hin y) (Ne.symm hne)
  have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin n)))
    (f := fun _ => (3 : ℕ)) (g := degree)
    (fun x _ => hin x) ⟨y, Finset.mem_univ _, hy⟩
  omega

private theorem resolveArcDomination {n : ℕ} (D : Fin n → Fin n → Prop)
    (hloop : ∀ x, ¬ D x x) (hori : ∀ x y, D x y → ¬ D y x)
    (hdeg : ∀ x, 3 ≤ (Finset.univ.filter (D x)).card)
    (ih : ∀ m < n, ∀ Q : Fin m → Fin m → Prop, 1 ≤ m →
      (∀ x, ¬ Q x x) → (∀ x, 3 ≤ (Finset.univ.filter (Q x)).card) → TwoCyclePacking Q) :
    ArcDominated D ∨ TwoCyclePacking D := by
  by_cases hdom : ArcDominated D
  · exact Or.inl hdom
  · unfold ArcDominated at hdom
    push Not at hdom
    obtain ⟨s, t, hst, hno⟩ := hdom
    obtain ⟨m, hm, hmn, Q, hqloop, hqdeg, lift⟩ :=
      smaller_digraph_of_undominated_arc D hloop hdeg s t hst (hori s t hst) hno
    exact Or.inr (lift (ih m hmn Q hm hqloop hqdeg))

private theorem exists_of_filter_card_pos {n : ℕ} {P : Fin n → Prop}
    (h : 0 < (Finset.univ.filter P).card) : ∃ x, P x := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h
  exact ⟨x, (Finset.mem_filter.mp hx).2⟩

theorem k2_outdeg3_thomassen_ok : BermondThomassenDicycDag.Specs.TwoCyclesOutDegreeThreeThomassenEliminatorSpec := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E hn heloop hedeg
    classical
    choose S hS hcard using fun x => Finset.exists_subset_card_eq (hedeg x)
    let D (x y : Fin n) := y ∈ S x
    have hsub (x y : Fin n) (h : D x y) : E x y := (Finset.mem_filter.mp (hS x h)).2
    have hloop (x : Fin n) : ¬ D x x := fun h => heloop x (hsub x x h)
    have hdeg (x : Fin n) : (@Finset.filter (Fin n) (D x)
        (fun y => Classical.propDecidable (D x y)) Finset.univ).card = 3 := by
      have he : @Finset.filter (Fin n) (D x) (fun y => Classical.propDecidable (D x y))
          Finset.univ = S x := by ext y; simp [D]
      rw [he, hcard x]
    suffices h : TwoCyclePacking D by
      obtain ⟨C, hc, hd⟩ := h
      refine ⟨C, ?_, hd⟩
      intro i
      obtain ⟨m, c, hm, hinj, hcs, hstep⟩ := hc i
      refine ⟨m, c, hm, hinj, hcs, ?_⟩
      intro j
      obtain ⟨k, hk, h⟩ := hstep j
      exact ⟨k, hk, hsub _ _ h⟩
    by_cases hori : ∀ x y, D x y → ¬ D y x
    · rcases resolveArcDomination D hloop hori (fun x => (hdeg x).ge) ih with hdom | hcycles
      · have hin := indegree_of_arc_dominated D hloop hori (fun x => (hdeg x).ge) hdom
        have hreg := indegree_eq_three D hdeg hin
        let R (x y : Fin n) := D y x
        have hrori (x y : Fin n) : R x y → ¬ R y x := hori y x
        rcases resolveArcDomination R hloop hrori (fun x => (hreg x).ge) ih with hrdom | hrcycles
        · let v : Fin n := ⟨0, by omega⟩
          have hin' : ∃ x, D x v :=
            exists_of_filter_card_pos ((by decide : 0 < 3).trans_le (hin v))
          have hout' : ∃ x, R x v :=
            exists_of_filter_card_pos ((by decide : 0 < 3).trans_le (hdeg v).ge)
          obtain ⟨A, hA, hav⟩ := cycle_in_inneighborhood_of_arc_dominated D hloop hdom v hin'
          obtain ⟨B, hB, hbv⟩ := cycle_in_inneighborhood_of_arc_dominated R hloop hrdom v hout'
          exact packTwo hA (cycle_reversal hB) (Finset.disjoint_left.mpr
            fun x ha hb => hori x v (hav x ha) (hbv x hb))
        · obtain ⟨C, hc, hd⟩ := hrcycles
          exact ⟨C, fun i => cycle_reversal (hc i), hd⟩
      · exact hcycles
    · push Not at hori
      obtain ⟨x, y, hxy, hyx⟩ := hori
      have hne : x ≠ y := fun he => hloop x (he.symm ▸ hxy)
      exact cyclesAfterShortCycle D hn hloop (fun v => (hdeg v).ge) {x,y}
        (bidirected_pair_is_cycle hne hxy hyx)
        (by have h := Finset.card_insert_le x ({y} : Finset (Fin n)); simpa using h)

end BermondThomassenDicycDag.TwoCyclesOutDegreeThreeThomassenEliminator
