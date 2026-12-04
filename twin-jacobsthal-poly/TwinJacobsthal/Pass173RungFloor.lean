import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace TwinJacobsthal.Pass173
open scoped BigOperators
noncomputable section

/-- The contribution of the block with integer part k to the truncated
64-point lower approximation of the fractional part. -/
noncomputable def lowerRungBlock (n k : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 63, if 64*k+j≤n then (1:ℝ) else 0) -
    63*(if 64*(k+1)≤n then (1:ℝ) else 0)

theorem lower_rung_block_eval (n k : ℕ) :
    lowerRungBlock n k = if n/64=k then ((n%64:ℕ):ℝ) else 0 := by
  unfold lowerRungBlock
  by_cases hk : n/64 = k
  · rw [if_pos hk, if_neg (by omega : ¬64*(k+1)≤n),mul_zero,sub_zero]
    have he : (Finset.Icc 1 63).filter (fun j => 64*k+j≤n) = Finset.Icc 1 (n%64) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter,he]
    simp
  · rw [if_neg hk]
    by_cases hu : n/64 < k
    · rw [if_neg (by omega : ¬64*(k+1)≤n),mul_zero,sub_zero]
      apply Finset.sum_eq_zero
      intro j _
      exact if_neg (by omega)
    · rw [if_pos (by omega : 64*(k+1)≤n)]
      rw [Finset.sum_congr rfl (show ∀ j ∈ Finset.Icc 1 63,
          (if 64*k+j≤n then (1:ℝ) else 0) = 1 by
        intro j hj
        have := (Finset.mem_Icc.mp hj).2
        exact if_pos (by omega))]
      norm_num

/-- The grid numerator below the fractional part is the unique active
rung among the first 48 integer parts. -/
theorem lower_rung_eval {n : ℕ} (hn : 64 ≤ n) :
    (∑ k ∈ Finset.Icc 1 48, lowerRungBlock n k) =
      if n/64 ≤ 48 then ((n%64:ℕ):ℝ) else 0 := by
  simp_rw [lower_rung_block_eval]
  by_cases h : n/64 ≤ 48
  · rw [if_pos h,Finset.sum_eq_single (n/64)]
    · simp
    · intro b _ hb
      exact if_neg (Ne.symm hb)
    · exact fun hh => (hh (Finset.mem_Icc.mpr ⟨by omega,h⟩)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k hk
    exact if_neg (by have := (Finset.mem_Icc.mp hk).2; omega)

/-- The lower and upper finite rung approximations enclose the fractional
part of every real x ≥ 1, with the full unit interval used in the tail. -/
theorem rounding_rungs {x : ℝ} (hx : 1 ≤ x) :
    let n := ⌊64*x⌋₊
    let r := ∑ k ∈ Finset.Icc 1 48, lowerRungBlock n k
    r/64 ≤ x-(⌊x⌋₊:ℝ) ∧
      x-(⌊x⌋₊:ℝ) ≤ (r+1+63*(if 49*64≤n then (1:ℝ) else 0))/64 := by
  let n := ⌊64*x⌋₊
  let q := ⌊x⌋₊
  have hn : 64 ≤ n := Nat.le_floor (by push_cast; linarith)
  have hfloorLo : (n:ℝ) ≤ 64*x := Nat.floor_le (by linarith)
  have hfloorHi : 64*x < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hqlo : (q:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hqhi : x < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have hq : n/64 = q := by
    have hq₁ : 64*q ≤ n := Nat.le_floor (by push_cast; linarith)
    have hq₂ : n < 64*(q+1) := by exact_mod_cast (show (n:ℝ)<64*((q:ℝ)+1) by linarith)
    omega
  have hmod : ((n%64:ℕ):ℝ)=(n:ℝ)-64*(q:ℝ) := by
    have h : n%64+64*q=n := by omega
    have hr : (n%64:ℕ)+(64*q:ℕ)=n := h
    apply eq_sub_of_add_eq
    exact_mod_cast hr
  change (∑ k ∈ Finset.Icc 1 48, lowerRungBlock n k)/64 ≤ x-(q:ℝ) ∧
    x-(q:ℝ) ≤ ((∑ k ∈ Finset.Icc 1 48, lowerRungBlock n k)+1+
      63*(if 49*64≤n then (1:ℝ) else 0))/64
  rw [lower_rung_eval hn,hmod]
  by_cases hl : n/64 ≤ 48
  · rw [if_pos hl,if_neg (by omega : ¬49*64≤n)]
    constructor <;> linarith only [hfloorLo,hfloorHi]
  · rw [if_neg hl,if_pos (by omega : 49*64≤n)]
    constructor <;> linarith only [hqlo,hqhi]

end
end TwinJacobsthal.Pass173
