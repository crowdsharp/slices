import WassersteinDualityDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

namespace WassersteinDualityDag.DoeblinMaximalDiagonalCouplingWitness

/- Adapts the maximal coupling construction from the albenweeks lemma #5062. -/
theorem doeblin_tv_coupling_ok : Specs.DoeblinMaximalDiagonalCouplingWitnessSpec := by
  intro n P Q h pSum qSum
  classical
  let m i := min (P i) (Q i)
  let l i := P i-m i
  let r i := Q i-m i
  let L := ∑ i, l i
  have hl i : 0≤l i := sub_nonneg.mpr (min_le_left _ _)
  have hr i : 0≤r i := sub_nonneg.mpr (min_le_right _ _)
  have hm i : 0≤m i := le_min (h i).1 (h i).2
  have hL : L = 1-∑ i, m i := by simp only [L, l, Finset.sum_sub_distrib, pSum]
  have hR : (∑ i, r i) = L := by simp only [hL, r, Finset.sum_sub_distrib, qSum]
  have hL0 : 0≤L := Finset.sum_nonneg fun i _ => hl i
  have cancel {x : ℝ} (hx : 0≤x) (hxl : x≤L) : x*L/L=x := by
    by_cases he : L=0
    · rw [he] at hxl ⊢
      simp [le_antisymm hxl hx]
    · exact mul_div_cancel_right₀ _ he
  have hxl i : l i≤L := Finset.single_le_sum (fun j _ => hl j) (Finset.mem_univ i)
  have hxr i : r i≤L := hR ▸ Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)
  have hd i : l i * r i = 0 := by
    rcases le_total (P i) (Q i) with he | he
    · simp [l, r, m, min_eq_left he]
    · simp [l, r, m, min_eq_right he]
  let π (i j : Fin n) := (if i=j then m i else 0) + l i*r j/L
  refine ⟨π,?_,?_,?_,?_⟩
  · intro i j
    apply add_nonneg _ (div_nonneg (mul_nonneg (hl i) (hr j)) hL0)
    split_ifs <;> first | exact hm i | exact le_rfl
  · intro i
    simp only [π,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,hR,cancel (hl i) (hxl i)]
    simp [l]
  · intro j
    simp only [π,Finset.sum_add_distrib,←Finset.sum_div,←Finset.sum_mul]
    change _+L*r j/L=Q j
    rw [mul_comm L,cancel (hr j) (hxr j)]
    simp [r]
  · have hab i : |P i-Q i|=P i+Q i-2*m i := by
      rw [← max_sub_min_eq_abs, max_comm (Q i) (P i), min_comm (Q i) (P i),
        ← max_add_min (P i) (Q i)]
      simp only [m, two_mul, ← sub_sub, add_sub_cancel_right]
    simp only [π,ite_true,hd,zero_div,add_zero,hab,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,pSum,qSum]
    ring

#print axioms doeblin_tv_coupling_ok
end WassersteinDualityDag.DoeblinMaximalDiagonalCouplingWitness
