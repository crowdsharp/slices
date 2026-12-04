import TwinJacobsthal.HarmonicBoundaryChecks

open scoped BigOperators
open ArithmeticFunction
namespace TwinJacobsthal
noncomputable section

/-- Inclusive summatory function, used only to bridge mathlib's Abel formula. -/
def inclusiveSum (f : ArithmeticFunction ℝ) (x : ℝ) : ℝ :=
  ∑ n∈Finset.Icc 0 ⌊x⌋₊,f n

theorem contourSum_eq_sum_range (f : ArithmeticFunction ℝ) (x : ℝ) :
    contourSum f x=∑ n∈Finset.range ⌈x⌉₊,f n := by
  rw [contourSum,contourBelow,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n=0
  · subst n; simp
  · rw [if_pos (Nat.pos_of_ne_zero hn)]

theorem inclusiveSum_eq_nat_contour (f : ArithmeticFunction ℝ) (x : ℝ) :
    inclusiveSum f x=contourSum f ((⌊x⌋₊+1:ℕ):ℝ) := by
  rw [contourSum_nat,Nat.range_succ_eq_Icc_zero]
  rfl

theorem contourBelow_subset_inclusive {x : ℝ} (hx : 0≤x) :
    contourBelow x⊆Finset.Icc 0 ⌊x⌋₊ := by
  intro n hn
  exact Finset.mem_Icc.mpr ⟨Nat.zero_le n,(Nat.le_floor_iff hx).mpr (mem_contourBelow.mp hn).2.le⟩

theorem inclusive_boundary_eq {x : ℝ} (hx : 0≤x) {n : ℕ}
    (hn : n∈Finset.Icc 0 ⌊x⌋₊) (hnot : n∉contourBelow x) : n=0 ∨ (n:ℝ)=x := by
  by_cases hn0 : n=0
  · exact Or.inl hn0
  · right
    have hnle : (n:ℝ)≤x := (Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hn).2
    have hnge : x≤(n:ℝ) := by
      by_contra h
      exact hnot (mem_contourBelow.mpr ⟨Nat.pos_of_ne_zero hn0,by linarith⟩)
    exact le_antisymm hnle hnge

/-- The boundary contribution cancels after subtracting the endpoint weight. -/
theorem inclusive_weight_difference (f : ArithmeticFunction ℝ) (w : ℝ→ℝ)
    {x : ℝ} (hx : 0≤x) :
    inclusiveSum (arithmeticTwist (fun n => w n) f) x-w x*inclusiveSum f x=
      contourSum (arithmeticTwist (fun n => w n) f) x-w x*contourSum f x := by
  simp only [inclusiveSum,contourSum,Finset.mul_sum,← Finset.sum_sub_distrib,
    arithmeticTwist_apply]
  symm
  apply Finset.sum_subset (contourBelow_subset_inclusive hx)
  intro n hn hnot
  rcases inclusive_boundary_eq hx hn hnot with rfl | hnx
  · simp
  · rw [hnx,sub_self]

theorem inclusiveSum_eq_contour_of_not_nat (f : ArithmeticFunction ℝ) {x : ℝ}
    (hnat : ∀ n : ℕ,(n:ℝ)≠x) : inclusiveSum f x=contourSum f x := by
  by_cases hx : 0≤x
  · symm
    apply Finset.sum_subset (contourBelow_subset_inclusive hx)
    intro n hn hnot
    rcases inclusive_boundary_eq hx hn hnot with rfl | hnx
    · simp
    · exact (hnat n hnx).elim
  · have hx1 : x≤1 := by linarith
    rw [contourSum_eq_zero_of_le_one f hx1]
    simp [inclusiveSum,Nat.floor_eq_zero.mpr (show x<1 by linarith)]

theorem reciprocalTwist_d6 : arithmeticTwist reciprocalWeight d6Arithmetic=t6Arithmetic := by
  rw [d6Arithmetic,arithmeticTwist_restrictSix]
  rfl

end
end TwinJacobsthal
