import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale N vs. Dirichlet Divisor Summatory D(N) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  25 ≤ x ∧ 1 ≤ y ∧ ∃ N ∈ ({25, 50, 100} : Finset ℕ), (N : ℝ) ≤ x ∧ y ≤ ((∑ k ∈ Finset.Icc 1 N, N / k : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
private theorem quotient_block (N lo hi q : ℕ) (hlo : 0 < lo)
    (hmin : q*(hi-1) ≤ N) (hmax : N < (q+1)*lo) :
    (∑ j ∈ Finset.Ico lo hi, N / j) = (hi-lo)*q := by
  calc
    _ = ∑ _ ∈ Finset.Ico lo hi, q := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hjlo,hjhi⟩ := Finset.mem_Ico.mp hj
      have hjpos := lt_of_lt_of_le hlo hjlo
      have hloq : q ≤ N / j := (Nat.le_div_iff_mul_le hjpos).2
        ((Nat.mul_le_mul_left q (show j ≤ hi-1 by omega)).trans hmin)
      have hhiq : N / j < q+1 := (Nat.div_lt_iff_lt_mul hjpos).2
        (hmax.trans_le (Nat.mul_le_mul_left (q+1) hjlo))
      omega
    _ = _ := by simp [Nat.card_Ico, Nat.nsmul_eq_mul]

private theorem exact_divisor_sum : (∑ j ∈ Finset.Icc 1 25, 25 / j : ℕ) = 87 := by
  have hb1 : (∑ j ∈ Finset.Ico 1 2, 25 / j : ℕ) = 25 := by
    simpa using quotient_block 25 1 2 25 (by norm_num) (by norm_num) (by norm_num)
  have hb2 : (∑ j ∈ Finset.Ico 2 3, 25 / j : ℕ) = 12 := by
    simpa using quotient_block 25 2 3 12 (by norm_num) (by norm_num) (by norm_num)
  have hs3 : (∑ j ∈ Finset.Ico 1 3, 25 / j : ℕ) = 37 := by
    have h := Finset.sum_Ico_consecutive (fun j : ℕ => 25 / j)
      (by norm_num : 1 ≤ 2) (by norm_num : 2 ≤ 3)
    rw [hb1, hb2] at h
    exact h.symm
  have hb3 : (∑ j ∈ Finset.Ico 3 4, 25 / j : ℕ) = 8 := by
    simpa using quotient_block 25 3 4 8 (by norm_num) (by norm_num) (by norm_num)
  have hs4 : (∑ j ∈ Finset.Ico 1 4, 25 / j : ℕ) = 45 := by
    have h := Finset.sum_Ico_consecutive (fun j : ℕ => 25 / j)
      (by norm_num : 1 ≤ 3) (by norm_num : 3 ≤ 4)
    rw [hs3, hb3] at h
    exact h.symm
  have hb4 : (∑ j ∈ Finset.Ico 4 5, 25 / j : ℕ) = 6 := by
    simpa using quotient_block 25 4 5 6 (by norm_num) (by norm_num) (by norm_num)
  have hs5 : (∑ j ∈ Finset.Ico 1 5, 25 / j : ℕ) = 51 := by
    have h := Finset.sum_Ico_consecutive (fun j : ℕ => 25 / j)
      (by norm_num : 1 ≤ 4) (by norm_num : 4 ≤ 5)
    rw [hs4, hb4] at h
    exact h.symm
  have hb5 : (∑ j ∈ Finset.Ico 5 6, 25 / j : ℕ) = 5 := by
    simpa using quotient_block 25 5 6 5 (by norm_num) (by norm_num) (by norm_num)
  have hs6 : (∑ j ∈ Finset.Ico 1 6, 25 / j : ℕ) = 56 := by
    have h := Finset.sum_Ico_consecutive (fun j : ℕ => 25 / j)
      (by norm_num : 1 ≤ 5) (by norm_num : 5 ≤ 6)
    rw [hs5, hb5] at h
    exact h.symm
  have hb6 : (∑ j ∈ Finset.Ico 6 7, 25 / j : ℕ) = 4 := by
    simpa using quotient_block 25 6 7 4 (by norm_num) (by norm_num) (by norm_num)
  have hs7 : (∑ j ∈ Finset.Ico 1 7, 25 / j : ℕ) = 60 := by
    have h := Finset.sum_Ico_consecutive (fun j : ℕ => 25 / j)
      (by norm_num : 1 ≤ 6) (by norm_num : 6 ≤ 7)
    rw [hs6, hb6] at h
    exact h.symm
  have hb7 : (∑ j ∈ Finset.Ico 7 9, 25 / j : ℕ) = 6 := by
    simpa using quotient_block 25 7 9 3 (by norm_num) (by norm_num) (by norm_num)
  have hs9 : (∑ j ∈ Finset.Ico 1 9, 25 / j : ℕ) = 66 := by
    have h := Finset.sum_Ico_consecutive (fun j : ℕ => 25 / j)
      (by norm_num : 1 ≤ 7) (by norm_num : 7 ≤ 9)
    rw [hs7, hb7] at h
    exact h.symm
  have hb9 : (∑ j ∈ Finset.Ico 9 13, 25 / j : ℕ) = 8 := by
    simpa using quotient_block 25 9 13 2 (by norm_num) (by norm_num) (by norm_num)
  have hs13 : (∑ j ∈ Finset.Ico 1 13, 25 / j : ℕ) = 74 := by
    have h := Finset.sum_Ico_consecutive (fun j : ℕ => 25 / j)
      (by norm_num : 1 ≤ 9) (by norm_num : 9 ≤ 13)
    rw [hs9, hb9] at h
    exact h.symm
  have hb13 : (∑ j ∈ Finset.Ico 13 26, 25 / j : ℕ) = 13 := by
    simpa using quotient_block 25 13 26 1 (by norm_num) (by norm_num) (by norm_num)
  have hs26 : (∑ j ∈ Finset.Ico 1 26, 25 / j : ℕ) = 87 := by
    have h := Finset.sum_Ico_consecutive (fun j : ℕ => 25 / j)
      (by norm_num : 1 ≤ 13) (by norm_num : 13 ≤ 26)
    rw [hs13, hb13] at h
    exact h.symm
  rw [← Finset.Ico_add_one_right_eq_Icc]
  exact hs26

theorem target_point : pareto_pred 25 87 := by
  refine ⟨by norm_num, by norm_num, 25, by simp, by norm_num, ?_⟩
  rw [exact_divisor_sum]
  norm_num

theorem upper_bound_for_any_valid_divisor_sum (C : ℝ) (h : pareto_pred 25 C) : C ≤ (87 : ℝ) := by
  obtain ⟨_,_,N,hN,hx,hy⟩ := h
  simp only [Finset.mem_insert,Finset.mem_singleton] at hN
  rcases hN with rfl | rfl | rfl
  · rw [exact_divisor_sum] at hy
    norm_num at hy
    exact hy
  · norm_num at hx
  · norm_num at hx

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.upper_bound_for_any_valid_divisor_sum
