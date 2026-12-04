import TwinJacobsthal.QLinearCoefficientPrimeSum
import TwinJacobsthal.QCoefficientNumerics

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section

/-- A telescoping tail budget for the positive prime logarithmic sum. -/
def qPrimeLogTail (x : ℝ) : ℝ := 3*(Real.log x+1)/(x-1)^2

theorem qPrimeLogTail_nonneg {x : ℝ} (hx : 5≤x) : 0≤qPrimeLogTail x := by
  unfold qPrimeLogTail
  exact div_nonneg (mul_nonneg (by norm_num) (by
    have := Real.log_nonneg (show 1≤x by linarith)
    linarith)) (sq_nonneg _)

theorem qPrimeLogWeight_le_tail_difference {x : ℝ} (hx : 5≤x) :
    qPrimeLogWeight x≤qPrimeLogTail x-qPrimeLogTail (x+1) := by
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
      3*(Real.log x+1)/(x-1)^2-3*(Real.log x+1/x+1)/x^2-
        6*Real.log x/((x-1)*(x^2+2)) := by
    have he :
        3*(Real.log x+1)/(x-1)^2-3*(Real.log x+1/x+1)/x^2-
          6*Real.log x/((x-1)*(x^2+2)) =
        3*Real.log x*(x^2+4*x-2)/(x^2*(x-1)^2*(x^2+2))+
          3*(x^2+x-1)/(x^3*(x-1)^2) := by
      field_simp
      ring
    rw [he]
    apply add_nonneg
    · apply div_nonneg _ (by positivity)
      exact mul_nonneg (mul_nonneg (by norm_num) hlog) (by nlinarith [sq_nonneg x])
    · apply div_nonneg _ (by positivity)
      nlinarith [sq_nonneg x]
  have hb : 3*(Real.log (x+1)+1)/x^2≤3*(Real.log x+1/x+1)/x^2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg x)
  unfold qPrimeLogWeight qPrimeLogTail
  have he : x+1-1=x := by ring
  rw [he]
  linarith

theorem qPrimeLogTerm_le_tail_difference {n : ℕ} (hn : 5≤n) :
    qPrimeLogTerm n≤qPrimeLogTail (n:ℝ)-qPrimeLogTail ((n:ℝ)+1) := by
  have hnr : (5:ℝ)≤n := by exact_mod_cast hn
  have hw := qPrimeLogWeight_le_tail_difference hnr
  unfold qPrimeLogTerm
  split_ifs
  · exact hw
  · exact (qPrimeLogWeight_nonneg hnr).trans hw

theorem qPrimeLogPartial_add (N k : ℕ) :
    qPrimeLogPartial (N+k)=qPrimeLogPartial N+
      ∑ i ∈ Finset.range k, qPrimeLogTerm (N+i) :=
  Finset.sum_range_add _ _ _

theorem qPrimeLogPartial_monotone : Monotone qPrimeLogPartial := by
  intro N M hNM
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [qPrimeLogPartial_add]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => qPrimeLogTerm_nonneg _))

theorem qPrimeLogPartial_finite_tail {N : ℕ} (hN : 5≤N) (k : ℕ) :
    qPrimeLogPartial (N+k)≤qPrimeLogPartial N+qPrimeLogTail (N:ℝ)-
      qPrimeLogTail ((N+k:ℕ):ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := qPrimeLogTerm_le_tail_difference (n:=N+k) (by omega)
    have he : qPrimeLogPartial (N+(k+1))=
        qPrimeLogPartial (N+k)+qPrimeLogTerm (N+k) := by
      change (∑ n ∈ Finset.range (N+(k+1)), qPrimeLogTerm n)=_
      rw [show N+(k+1)=(N+k)+1 by omega, Finset.sum_range_succ]
      rfl
    rw [he]
    simp only [Nat.cast_add, Nat.cast_one] at *
    have he : (N:ℝ)+((k:ℝ)+1)=((N:ℝ)+(k:ℝ))+1 := by ring
    rw [he]
    linarith

/-- Every cutoff supplies rigorous lower and upper bounds on the infinite prime sum. -/
theorem qPrimeLogSum_partial_bounds {N : ℕ} (hN : 5≤N) :
    qPrimeLogPartial N≤qPrimeLogSum ∧
      qPrimeLogSum≤qPrimeLogPartial N+qPrimeLogTail (N:ℝ) := by
  constructor
  · apply ge_of_tendsto qPrimeLogPartial_tendsto
    filter_upwards [eventually_ge_atTop N] with M hM
    exact qPrimeLogPartial_monotone hM
  · apply le_of_tendsto qPrimeLogPartial_tendsto
    filter_upwards [eventually_ge_atTop N] with M hM
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hM
    have h := qPrimeLogPartial_finite_tail hN k
    have hpos := qPrimeLogTail_nonneg (x:=((N+k:ℕ):ℝ)) (by exact_mod_cast (show 5≤N+k by omega))
    linarith

theorem qContourLinearCoefficient_partial_bounds {N : ℕ} (hN : 5≤N) :
    qContourLeadingCoefficient*(6*sixWheelEulerConstant-1+qPrimeLogPartial N)≤
      qContourLinearCoefficient ∧
    qContourLinearCoefficient≤qContourLeadingCoefficient*
      (6*sixWheelEulerConstant-1+qPrimeLogPartial N+qPrimeLogTail (N:ℝ)) := by
  rw [qContourLinearCoefficient_prime_sum]
  have h := qPrimeLogSum_partial_bounds hN
  constructor <;> apply mul_le_mul_of_nonneg_left _ qContourLeadingCoefficient_positive.le <;> linarith

end
end TwinJacobsthal
