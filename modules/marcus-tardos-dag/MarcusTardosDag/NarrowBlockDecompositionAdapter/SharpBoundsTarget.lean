import MarcusTardosDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open MarcusTardosDag.Specs

namespace MarcusTardosDag.NarrowBlockDecompositionAdapter

private theorem quotientFiber_card_le {n b : ℕ} (hb : 0 < b) (q : ℕ)
    (s : Finset (Fin n)) (hs : ∀ x ∈ s, x.val / b = q) : s.card ≤ b := by
  classical
  calc
    s.card ≤ (Finset.range b).card := by
      apply Finset.card_le_card_of_injOn (fun x : Fin n => x.val % b)
      · intro x hx
        exact Finset.mem_range.mpr (Nat.mod_lt _ hb)
      · intro x hx y hy heq
        apply Fin.ext
        have hxsplit := Nat.mod_add_div x.val b
        have hysplit := Nat.mod_add_div y.val b
        rw [hs x hx] at hxsplit
        rw [hs y hy] at hysplit
        change x.val % b = y.val % b at heq
        rw [heq] at hxsplit
        exact hxsplit.symm.trans hysplit
    _ = b := Finset.card_range b

theorem narrow_block_decomp_ok : NarrowBlockDecompositionAdapterSpec := by
  classical
  intro n m b k A _ hb hn
  let blockIndex (i : Fin n) : Fin m :=
    ⟨i.val / b, (Nat.div_lt_iff_lt_mul hb).2 (i.isLt.trans_le hn)⟩
  let index (p : Fin n × Fin n) : Fin m × Fin m :=
    (blockIndex p.1, blockIndex p.2)
  let ones := Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = true)
  let cell (q : Fin m × Fin m) := ones.filter (fun p => index p = q)
  let rows (q : Fin m × Fin m) := Finset.univ.filter (fun i : Fin n =>
    i.val / b = q.1.val ∧ ∃ j : Fin n, j.val / b = q.2.val ∧ A i j = true)
  let cols (q : Fin m × Fin m) := Finset.univ.filter (fun j : Fin n =>
    j.val / b = q.2.val ∧ ∃ i : Fin n, i.val / b = q.1.val ∧ A i j = true)
  let active (q : Fin m × Fin m) : ℕ :=
    if contractBlocks m b A q.1 q.2 = true then 1 else 0
  let wide (q : Fin m × Fin m) : ℕ := if k ≤ (cols q).card then 1 else 0
  let tall (q : Fin m × Fin m) : ℕ := if k ≤ (rows q).card then 1 else 0
  have hsum : ones.card = ∑ q, (cell q).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hblock (q : Fin m × Fin m) : (cell q).card ≤ (rows q).card * (cols q).card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card
    rintro ⟨i, j⟩ hp
    have hval : i.val / b = q.1.val ∧ j.val / b = q.2.val := by
      have hi := (Finset.mem_filter.mp hp).2
      exact ⟨congrArg (fun v : Fin m × Fin m => v.1.val) hi,
        congrArg (fun v : Fin m × Fin m => v.2.val) hi⟩
    have hA := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval.1, j, hval.2, hA⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval.2, i, hval.1, hA⟩⟩
  have hcap (q : Fin m × Fin m) : (cell q).card ≤ b ^ 2 := by
    rw [pow_two]
    exact (hblock q).trans
      (Nat.mul_le_mul (quotientFiber_card_le hb _ _ (fun _ hi => (Finset.mem_filter.mp hi).2.1))
        (quotientFiber_card_le hb _ _ (fun _ hj => (Finset.mem_filter.mp hj).2.1)))
  have hcell (q : Fin m × Fin m) :
      (cell q).card ≤ (k - 1) ^ 2 * active q + b ^ 2 * (wide q + tall q) := by
    by_cases hw : k ≤ (cols q).card
    · exact (hcap q).trans (by simp [wide, hw, Nat.mul_add]; omega)
    by_cases ht : k ≤ (rows q).card
    · exact (hcap q).trans (by simp [wide, tall, hw, ht])
    by_cases ha : contractBlocks m b A q.1 q.2 = true
    · simp only [active, wide, tall, ha, hw, ht, ite_true, ite_false, mul_one, add_zero, mul_zero]
      rw [pow_two]
      exact (hblock q).trans (Nat.mul_le_mul (by omega) (by omega))
    · have he : cell q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hi := (Finset.mem_filter.mp hp).2
        apply ha
        apply decide_eq_true
        exact ⟨p, congrArg (fun v : Fin m × Fin m => v.1.val) hi,
          congrArg (fun v : Fin m × Fin m => v.2.val) hi,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩
      simp [he]
  have hActive : (∑ q, active q) = onesCount (contractBlocks m b A) := by
    unfold active onesCount
    exact Finset.sum_boole _ _
  have hWide : (∑ q, wide q) = ∑ J : Fin m, wideBlocksInCol m b k A J := by
    rw [← Finset.univ_product_univ, Finset.sum_product_right]
    apply Finset.sum_congr rfl
    intro J _
    unfold wide cols wideBlocksInCol
    exact Finset.sum_boole _ _
  have hTall : (∑ q, tall q) = ∑ I : Fin m, tallBlocksInRow m b k A I := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro I _
    unfold tall rows tallBlocksInRow
    exact Finset.sum_boole _ _
  change ones.card ≤ _
  calc
    _ ≤ ∑ q, ((k - 1) ^ 2 * active q + b ^ 2 * (wide q + tall q)) := by
      rw [hsum]
      exact Finset.sum_le_sum (fun q _ => hcell q)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, hActive, hWide, hTall]

#print axioms narrow_block_decomp_ok

end MarcusTardosDag.NarrowBlockDecompositionAdapter
