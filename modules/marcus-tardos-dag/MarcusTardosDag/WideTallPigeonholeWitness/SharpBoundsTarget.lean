import MarcusTardosDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

open MarcusTardosDag.Specs

namespace MarcusTardosDag.WideTallPigeonholeWitness

private theorem wide_bound {n m b k : ℕ} (π : Equiv.Perm (Fin k))
    (A : Fin n → Fin n → Bool) (hb : 1 ≤ b) (hav : avoidsPerm A π) (J : Fin m) :
    wideBlocksInCol m b k A J ≤ (k - 1) * Nat.choose b k := by
  classical
  let supported (I : Fin m) := Finset.univ.filter (fun j : Fin n =>
    j.val / b = J.val ∧ ∃ i : Fin n, i.val / b = I.val ∧ A i j = true)
  let columns := Finset.univ.filter (fun j : Fin n => j.val / b = J.val)
  let wide := Finset.univ.filter (fun I : Fin m => k ≤ (supported I).card)
  have hcol : columns.card ≤ b := by
    rw [← Finset.card_range b]
    apply Finset.card_le_card_of_injOn (fun j : Fin n => j.val % b)
    · intro j _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hb)
    · intro x hx y hy heq
      apply Fin.ext
      have hxsplit := Nat.mod_add_div x.val b
      have hysplit := Nat.mod_add_div y.val b
      rw [(Finset.mem_filter.mp hx).2] at hxsplit
      rw [(Finset.mem_filter.mp hy).2] at hysplit
      change x.val % b = y.val % b at heq
      rw [heq] at hxsplit
      exact hxsplit.symm.trans hysplit
  have hChoice (I : Fin m) (hI : I ∈ wide) :
      ∃ S ⊆ supported I, Finset.card S = k :=
    Finset.exists_subset_card_eq (Finset.mem_filter.mp hI).2
  let take (I : Fin m) : Finset (Fin n) :=
    if hi : I ∈ wide then Classical.choose (hChoice I hi) else ∅
  have hChosen {I : Fin m} (hi : I ∈ wide) : take I ⊆ supported I ∧ (take I).card = k := by
    simpa [take, hi] using Classical.choose_spec (hChoice I hi)
  let targets := columns.powersetCard k
  have hMaps : (↑wide : Set (Fin m)).MapsTo take (↑targets : Set (Finset (Fin n))) := by
    intro I hi
    refine Finset.mem_powersetCard.mpr ⟨?_, (hChosen hi).2⟩
    intro j hj
    have h := Finset.mem_filter.mp ((hChosen hi).1 hj)
    exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
  have hFiber (S : Finset (Fin n)) (hS : S ∈ targets) :
      (wide.filter (fun I => take I = S)).card ≤ k - 1 := by
    by_contra! hlarge
    have hEnough : k ≤ (wide.filter (fun I => take I = S)).card := by omega
    obtain ⟨large, hlargeSub, hlargeCard⟩ := Finset.exists_subset_card_eq hEnough
    let blockRow : Fin k ↪o Fin m := large.orderEmbOfFin hlargeCard
    let realCol : Fin k ↪o Fin n := S.orderEmbOfFin (Finset.mem_powersetCard.mp hS).2
    have hrowExists (i : Fin k) :
        ∃ row : Fin n, row.val / b = (blockRow i).val ∧ A row (realCol (π i)) = true := by
      have hI : blockRow i ∈ wide.filter (fun I => take I = S) :=
        hlargeSub (Finset.orderEmbOfFin_mem _ _ _)
      have hs : realCol (π i) ∈ take (blockRow i) := by
        rw [(Finset.mem_filter.mp hI).2]
        exact Finset.orderEmbOfFin_mem _ _ _
      exact (Finset.mem_filter.mp ((hChosen (Finset.mem_filter.mp hI).1).1 hs)).2.2
    choose realRow hrealDiv hrealEntry using hrowExists
    apply hav
    refine ⟨realRow, realCol, ?_, realCol.strictMono, hrealEntry⟩
    intro i j hij
    have hBlock : (blockRow i).val < (blockRow j).val := blockRow.strictMono hij
    by_contra! hNot
    have hNat : (realRow j).val ≤ (realRow i).val := hNot
    have hLe : (realRow j).val / b ≤ (realRow i).val / b := Nat.div_le_div_right hNat
    rw [hrealDiv, hrealDiv] at hLe
    omega
  change wide.card ≤ _
  calc
    wide.card = ∑ S ∈ targets, (wide.filter (fun I => take I = S)).card :=
      Finset.card_eq_sum_card_fiberwise hMaps
    _ ≤ ∑ _ ∈ targets, (k - 1) := Finset.sum_le_sum hFiber
    _ = (k - 1) * Nat.choose columns.card k := by
      simp [targets, Finset.card_powersetCard, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_choose k hcol)

theorem wide_tall_pigeonhole_ok : WideTallPigeonholeWitnessSpec := by
  intro n m b k π A _ hb hav
  refine ⟨wide_bound π A hb hav, ?_⟩
  let transpose (i j : Fin n) := A j i
  have ht : avoidsPerm transpose π.symm := by
    intro h
    obtain ⟨r, c, hr, hc, he⟩ := h
    apply hav
    refine ⟨c, r, hc, hr, fun i => ?_⟩
    simpa [transpose] using he (π i)
  intro I
  exact wide_bound π.symm transpose hb ht I

#print axioms wide_tall_pigeonhole_ok

end MarcusTardosDag.WideTallPigeonholeWitness
