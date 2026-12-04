import TwinJacobsthal.GLogCoefficientPrimeSum

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section

/-- A telescoping tail budget for the positive prime logarithmic sum. -/
def gPrimeLogTail (x : ℝ) : ℝ := 2*(Real.log x+1)/(x-1)

theorem gPrimeLogTail_nonneg {x : ℝ} (hx : 5≤x) : 0≤gPrimeLogTail x := by
  unfold gPrimeLogTail
  exact div_nonneg (mul_nonneg (by norm_num) (by
    have := Real.log_nonneg (show 1≤x by linarith)
    linarith)) (by linarith)

theorem gPrimeLogWeight_le_tail_difference {x : ℝ} (hx : 5≤x) :
    gPrimeLogWeight x≤gPrimeLogTail x-gPrimeLogTail (x+1) := by
  have h0 : 0<x := by linarith
  have h1 : 0<x-1 := by linarith
  have hlog : 0≤Real.log x := Real.log_nonneg (by linarith)
  have hstep : Real.log (x+1)≤Real.log x+1/x := by
    have h := Real.log_le_sub_one_of_pos (div_pos (show 0<x+1 by linarith) h0)
    rw [Real.log_div (by linarith) h0.ne'] at h
    have he : (x+1)/x-1=1/x := by field_simp
    rw [he] at h
    linarith
  have hrat : 0≤
      2*(Real.log x+1)/(x-1)-2*(Real.log x+1/x+1)/x-
        2*Real.log x/(x*(x-1)) := by
    have he :
        2*(Real.log x+1)/(x-1)-2*(Real.log x+1/x+1)/x-
          2*Real.log x/(x*(x-1)) = 2/(x^2*(x-1)) := by
      field_simp
      ring
    rw [he]
    positivity
  have hb : 2*(Real.log (x+1)+1)/x≤2*(Real.log x+1/x+1)/x :=
    div_le_div_of_nonneg_right (by linarith) h0.le
  unfold gPrimeLogWeight gPrimeLogTail
  rw [show x+1-1=x by ring]
  linarith

theorem gPrimeLogTerm_le_tail_difference {n : ℕ} (hn : 5≤n) :
    gPrimeLogTerm n≤gPrimeLogTail (n:ℝ)-gPrimeLogTail ((n:ℝ)+1) := by
  have hnr : (5:ℝ)≤n := by exact_mod_cast hn
  have hw := gPrimeLogWeight_le_tail_difference hnr
  unfold gPrimeLogTerm
  split_ifs
  · exact hw
  · exact (gPrimeLogWeight_nonneg hnr).trans hw

theorem gPrimeLogPartial_add (N k : ℕ) :
    gPrimeLogPartial (N+k)=gPrimeLogPartial N+
      ∑ i ∈ Finset.range k, gPrimeLogTerm (N+i) :=
  Finset.sum_range_add _ _ _

theorem gPrimeLogPartial_monotone : Monotone gPrimeLogPartial := by
  intro N M hNM
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [gPrimeLogPartial_add]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => gPrimeLogTerm_nonneg _))

theorem gPrimeLogPartial_finite_tail {N : ℕ} (hN : 5≤N) (k : ℕ) :
    gPrimeLogPartial (N+k)≤gPrimeLogPartial N+gPrimeLogTail (N:ℝ)-
      gPrimeLogTail ((N+k:ℕ):ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := gPrimeLogTerm_le_tail_difference (n:=N+k) (by omega)
    have he : gPrimeLogPartial (N+(k+1))=
        gPrimeLogPartial (N+k)+gPrimeLogTerm (N+k) := by
      change (∑ n ∈ Finset.range (N+(k+1)), gPrimeLogTerm n)=_
      rw [show N+(k+1)=(N+k)+1 by omega, Finset.sum_range_succ]
      rfl
    rw [he]
    simp only [Nat.cast_add, Nat.cast_one] at *
    have he : (N:ℝ)+((k:ℝ)+1)=((N:ℝ)+(k:ℝ))+1 := by ring
    rw [he]
    linarith

/-- Every cutoff supplies rigorous lower and upper bounds on the infinite prime sum. -/
theorem gPrimeLogSum_partial_bounds {N : ℕ} (hN : 5≤N) :
    gPrimeLogPartial N≤gPrimeLogSum ∧
      gPrimeLogSum≤gPrimeLogPartial N+gPrimeLogTail (N:ℝ) := by
  constructor
  · apply ge_of_tendsto gPrimeLogPartial_tendsto
    filter_upwards [eventually_ge_atTop N] with M hM
    exact gPrimeLogPartial_monotone hM
  · apply le_of_tendsto gPrimeLogPartial_tendsto
    filter_upwards [eventually_ge_atTop N] with M hM
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hM
    have h := gPrimeLogPartial_finite_tail hN k
    have hpos := gPrimeLogTail_nonneg (x:=((N+k:ℕ):ℝ)) (by exact_mod_cast (show 5≤N+k by omega))
    linarith

theorem gContourLogCoefficient_partial_bounds {N : ℕ} (hN : 5≤N) :
    gContourLeadingCoefficient*(12*sixWheelEulerConstant+2*gPrimeLogPartial N)≤
      gContourLogCoefficient ∧
    gContourLogCoefficient≤gContourLeadingCoefficient*
      (12*sixWheelEulerConstant+2*gPrimeLogPartial N+2*gPrimeLogTail (N:ℝ)) := by
  rw [gContourLogCoefficient_prime_sum]
  have h := gPrimeLogSum_partial_bounds hN
  constructor <;> apply mul_le_mul_of_nonneg_left _ gContourLeadingCoefficient_pos.le <;> linarith

end
end TwinJacobsthal
