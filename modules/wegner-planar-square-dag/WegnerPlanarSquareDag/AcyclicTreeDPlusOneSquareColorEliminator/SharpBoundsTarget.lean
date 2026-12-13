import WegnerPlanarSquareDag.Specs
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.SplitIfs

open scoped Classical

namespace WegnerPlanarSquareDag.AcyclicTreeDPlusOneSquareColorEliminator

private theorem colorByRank {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (rank : V → ℕ) (inj : Function.Injective rank)
    (R : V → V → Prop) (symR : ∀ u v, R u v → R v u)
    (noLoop : ∀ u v, R u v → u ≠ v)
    (forb : V → Finset V) (contains : ∀ u v, rank v < rank u → R u v → v ∈ forb u)
    (small : ∀ u, (forb u).card ≤ d) :
    ∃ f : V → Fin (d+1), ∀ u v, R u v → f u ≠ f v := by
  classical
  have partialColor (S : Finset V) : ∃ f : V → Fin (d+1),
      ∀ u ∈ S, ∀ v ∈ S, R u v → f u ≠ f v := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hS : S.Nonempty
      · obtain ⟨w, hw, hmax⟩ := S.exists_max_image rank hS
        obtain ⟨f, hf⟩ := ih _ (Finset.erase_ssubset hw)
        have hsize : ((forb w).image f).card < (Finset.univ : Finset (Fin (d+1))).card := by
          simp only [Finset.card_univ, Fintype.card_fin]
          exact Finset.card_image_le.trans_lt (Nat.lt_succ_of_le (small w))
        obtain ⟨c, _, hnew⟩ := Finset.exists_mem_notMem_of_card_lt_card hsize
        have fresh (v : V) (hv : v ∈ S) (hne : v ≠ w) (hr : R w v) : c ≠ f v := by
          have hlt := lt_of_le_of_ne (hmax v hv) (fun h => hne (inj h))
          intro he
          exact hnew (he ▸ Finset.mem_image_of_mem f (contains w v hlt hr))
        refine ⟨Function.update f w c, ?_⟩
        intro u hu v hv h
        have hne := noLoop u v h
        by_cases he : u = w
        · subst u
          simpa [Function.update_of_ne hne.symm] using fresh v hv hne.symm h
        · by_cases hvw : v = w
          · subst v
            simpa [Function.update_of_ne he] using (fresh u hu he (symR u w h)).symm
          · simpa [Function.update_of_ne he, Function.update_of_ne hvw] using
              hf u (Finset.mem_erase.mpr ⟨he, hu⟩) v (Finset.mem_erase.mpr ⟨hvw, hv⟩) h
      · have he := Finset.not_nonempty_iff_eq_empty.mp hS
        exact ⟨fun _ => 0, by simp [he]⟩
  obtain ⟨f, hf⟩ := partialColor Finset.univ
  exact ⟨f, fun u v => hf u (Finset.mem_univ _) v (Finset.mem_univ _)⟩
theorem tree_d_plus1_wegner_ok : WegnerPlanarSquareDag.Specs.AcyclicTreeDPlusOneSquareColorEliminatorSpec := by
  classical
  intro n d G hd hdeg ⟨rank, inj, hParent⟩
  let R (u v : Fin n) := u ≠ v ∧ (G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v)
  have relSym (u v) : R u v → R v u := by
    rintro ⟨hne, ha | ⟨w, hw, hv⟩⟩
    · exact ⟨hne.symm, Or.inl ha.symm⟩
    · exact ⟨hne.symm, Or.inr ⟨w, hv.symm, hw.symm⟩⟩
  let parents (u : Fin n) : Finset (Fin n) := Finset.univ.filter fun w => G.Adj u w ∧ rank w < rank u
  let row (u w : Fin n) := insert w ((G.neighborFinset w).erase u)
  let forb (u : Fin n) := (parents u).biUnion (row u)
  have hit (u v : Fin n) (hr : rank v < rank u) (h : R u v) : v ∈ forb u := by
    obtain ⟨hne, hu | ⟨w, huw, hwv⟩⟩ := h
    · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hr⟩,
        Finset.mem_insert_self _ _⟩
    · have hruw : rank w < rank u := by
        by_contra! hbad
        have hwne : w ≠ u := huw.ne'
        have hrne : rank u ≠ rank w := fun he => hwne (inj he).symm
        have huLt : rank u < rank w := lt_of_le_of_ne hbad hrne
        have hvLt := hr.trans huLt
        have huP : u ∈ parents w :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw.symm, huLt⟩
        have hvP : v ∈ parents w :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv, hvLt⟩
        exact hne (Finset.card_le_one_iff.mp (hParent w) huP hvP)
      exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw, hruw⟩,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne.symm, (G.mem_neighborFinset _ _).mpr hwv⟩)⟩
  have cap (u : Fin n) : (forb u).card ≤ d := by
    have rowCap (w : Fin n) (hw : w ∈ parents u) : (row u w).card ≤ d := by
      have hw' := (Finset.mem_filter.mp hw).2.1
      have hu : u ∈ G.neighborFinset w := (G.mem_neighborFinset _ _).mpr hw'.symm
      exact ((Finset.card_insert_le _ _).trans_eq (Finset.card_erase_add_one hu)).trans
        (by simpa [SimpleGraph.neighborFinset_eq_filter] using hdeg w)
    calc
      _ ≤ ∑ w ∈ parents u, (row u w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ parents u, d := Finset.sum_le_sum fun w hw => rowCap w hw
      _ = (parents u).card*d := by simp
      _ ≤ d := by simpa using Nat.mul_le_mul_right d (hParent u)
  obtain ⟨f, hf⟩ := colorByRank rank inj R relSym (fun u v h => h.1) forb hit cap
  have hcap : d+1 ≤ Specs.wegnerBound d := by
    unfold Specs.wegnerBound
    split_ifs <;> omega
  refine ⟨fun v => ⟨(f v).val, (f v).isLt.trans_le hcap⟩, ?_⟩
  intro u v hne hrel he
  exact hf u v ⟨hne, hrel⟩ (Fin.ext (congrArg (fun a : Fin (Specs.wegnerBound d) => a.val) he))

end WegnerPlanarSquareDag.AcyclicTreeDPlusOneSquareColorEliminator
