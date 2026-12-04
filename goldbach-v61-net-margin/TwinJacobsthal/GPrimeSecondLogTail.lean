import TwinJacobsthal.GConstantCoefficientPrimeSum

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section

/-- A telescoping tail budget for the positive prime logarithmic sum. -/
def gPrimeSecondLogTail (x : ℝ) : ℝ := 8*((Real.log x)^2+2*Real.log x+2)/(x-1)

theorem gPrimeSecondLogTail_nonneg {x : ℝ} (hx : 5≤x) : 0≤gPrimeSecondLogTail x := by
  unfold gPrimeSecondLogTail
  have hlog : 0≤Real.log x := Real.log_nonneg (by linarith)
  exact div_nonneg (by positivity) (by linarith)

theorem gPrimeSecondLogWeight_le_tail_difference {x : ℝ} (hx : 5≤x) :
    gPrimeSecondLogWeight x≤gPrimeSecondLogTail x-gPrimeSecondLogTail (x+1) := by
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
      8*((Real.log x)^2+2*Real.log x+2)/(x-1)-
        8*((Real.log x+1/x)^2+2*(Real.log x+1/x)+2)/x-gPrimeSecondLogWeight x := by
    have he :
        8*((Real.log x)^2+2*Real.log x+2)/(x-1)-
          8*((Real.log x+1/x)^2+2*(Real.log x+1/x)+2)/x-gPrimeSecondLogWeight x =
        2*(Real.log x)^2*(x-2)/(x^2*(x-1)^2)+
          16*Real.log x/(x^2*(x-1))+8*(x+1)/(x^3*(x-1)) := by
      unfold gPrimeSecondLogWeight
      field_simp
      ring
    rw [he]
    have hx2 : 0≤x-2 := by linarith
    positivity
  have hs := pow_le_pow_left₀ (Real.log_nonneg (show 1≤x+1 by linarith)) hstep 2
  have hb : 8*((Real.log (x+1))^2+2*Real.log (x+1)+2)/x≤
      8*((Real.log x+1/x)^2+2*(Real.log x+1/x)+2)/x :=
    div_le_div_of_nonneg_right (by linarith) h0.le
  unfold gPrimeSecondLogTail
  rw [show x+1-1=x by ring]
  linarith

theorem gPrimeSecondLogTerm_le_tail_difference {n : ℕ} (hn : 5≤n) :
    gPrimeSecondLogTerm n≤gPrimeSecondLogTail (n:ℝ)-gPrimeSecondLogTail ((n:ℝ)+1) := by
  have hnr : (5:ℝ)≤n := by exact_mod_cast hn
  have hw := gPrimeSecondLogWeight_le_tail_difference hnr
  unfold gPrimeSecondLogTerm
  split_ifs
  · exact hw
  · exact (gPrimeSecondLogWeight_nonneg hnr).trans hw

theorem gPrimeSecondLogPartial_add (N k : ℕ) :
    gPrimeSecondLogPartial (N+k)=gPrimeSecondLogPartial N+
      ∑ i ∈ Finset.range k, gPrimeSecondLogTerm (N+i) :=
  Finset.sum_range_add _ _ _

theorem gPrimeSecondLogPartial_monotone : Monotone gPrimeSecondLogPartial := by
  intro N M hNM
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [gPrimeSecondLogPartial_add]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => gPrimeSecondLogTerm_nonneg _))

theorem gPrimeSecondLogPartial_finite_tail {N : ℕ} (hN : 5≤N) (k : ℕ) :
    gPrimeSecondLogPartial (N+k)≤gPrimeSecondLogPartial N+gPrimeSecondLogTail (N:ℝ)-
      gPrimeSecondLogTail ((N+k:ℕ):ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := gPrimeSecondLogTerm_le_tail_difference (n:=N+k) (by omega)
    have he : gPrimeSecondLogPartial (N+(k+1))=
        gPrimeSecondLogPartial (N+k)+gPrimeSecondLogTerm (N+k) := by
      change (∑ n ∈ Finset.range (N+(k+1)), gPrimeSecondLogTerm n)=_
      rw [show N+(k+1)=(N+k)+1 by omega, Finset.sum_range_succ]
      rfl
    rw [he]
    simp only [Nat.cast_add, Nat.cast_one] at *
    have he : (N:ℝ)+((k:ℝ)+1)=((N:ℝ)+(k:ℝ))+1 := by ring
    rw [he]
    linarith

/-- Every cutoff supplies rigorous lower and upper bounds on the infinite prime sum. -/
theorem gPrimeSecondLogSum_partial_bounds {N : ℕ} (hN : 5≤N) :
    gPrimeSecondLogPartial N≤gPrimeSecondLogSum ∧
      gPrimeSecondLogSum≤gPrimeSecondLogPartial N+gPrimeSecondLogTail (N:ℝ) := by
  constructor
  · apply ge_of_tendsto gPrimeSecondLogPartial_tendsto
    filter_upwards [eventually_ge_atTop N] with M hM
    exact gPrimeSecondLogPartial_monotone hM
  · apply le_of_tendsto gPrimeSecondLogPartial_tendsto
    filter_upwards [eventually_ge_atTop N] with M hM
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hM
    have h := gPrimeSecondLogPartial_finite_tail hN k
    have hpos := gPrimeSecondLogTail_nonneg (x:=((N+k:ℕ):ℝ)) (by exact_mod_cast (show 5≤N+k by omega))
    linarith

end
end TwinJacobsthal
