import TwinJacobsthal.T6ConstantHyperbola
import TwinJacobsthal.EulerConstantPreciseNumerics
import TwinJacobsthal.RationalLogFast

open scoped BigOperators
namespace TwinJacobsthal

def wheelHarmonicRational (N : ℕ) : ℚ :=
  ∑ n∈Finset.range N,if 0<n ∧ n.Coprime 6 then (n:ℚ)⁻¹ else 0

def wheelLogRationalLower (n : ℕ) : ℚ :=
  if 0<n ∧ n.Coprime 6 then rationalLogLowerFast n (logDyadicExponentPrecise n)/n else 0

def wheelLogRationalUpper (n : ℕ) : ℚ :=
  if 0<n ∧ n.Coprime 6 then rationalLogUpperFast n (logDyadicExponentPrecise n)/n else 0

noncomputable section

def wheelLogTerm (n : ℕ) : ℝ :=
  if 0<n ∧ n.Coprime 6 then Real.log (n:ℝ)/(n:ℝ) else 0

theorem wheelHarmonic_nat_eq_rational (N : ℕ) :
    wheelHarmonic (N:ℝ)=(wheelHarmonicRational N:ℝ) := by
  rw [wheelHarmonic_eq_sum]
  simp only [wheelHarmonicRational,contourBelow,Nat.ceil_natCast,Finset.sum_filter,
    Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp_all

theorem wheelLogHarmonic_nat_eq_sum (N : ℕ) :
    wheelLogHarmonic (N:ℝ)=∑ n∈Finset.range N,wheelLogTerm n := by
  simp only [wheelLogHarmonic,contourBelow,Nat.ceil_natCast,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : 0<n <;> by_cases hc : n.Coprime 6 <;> simp [wheelLogTerm,hn,hc]

theorem wheelLogTerm_rational_bounds (n : ℕ) :
    (wheelLogRationalLower n:ℝ)≤wheelLogTerm n ∧
      wheelLogTerm n≤(wheelLogRationalUpper n:ℝ) := by
  by_cases hn : 0<n ∧ n.Coprime 6
  · have hlo := rationalLogLowerPrecise_le_log (n:=n) (m:=20) hn.1
      (le_pow_logDyadicExponentPrecise n)
    have hhi := log_le_rationalLogUpperPrecise (n:=n) (m:=20) hn.1
      (le_pow_logDyadicExponentPrecise n)
    simp only [wheelLogRationalLower,wheelLogRationalUpper,wheelLogTerm,if_pos hn,
      Rat.cast_div,Rat.cast_natCast]
    rw [rationalLogLowerFast_eq hn.1 (le_pow_logDyadicExponentPrecise n),
      rationalLogUpperFast_eq hn.1 (le_pow_logDyadicExponentPrecise n)]
    exact ⟨div_le_div_of_nonneg_right hlo (Nat.cast_nonneg n),
      div_le_div_of_nonneg_right hhi (Nat.cast_nonneg n)⟩
  · simp [wheelLogRationalLower,wheelLogRationalUpper,wheelLogTerm,hn]

theorem wheelLogHarmonic_rational_bounds (N : ℕ) :
    ((∑ n∈Finset.range N,wheelLogRationalLower n:ℚ):ℝ)≤wheelLogHarmonic (N:ℝ) ∧
      wheelLogHarmonic (N:ℝ)≤((∑ n∈Finset.range N,wheelLogRationalUpper n:ℚ):ℝ) := by
  rw [wheelLogHarmonic_nat_eq_sum,Rat.cast_sum,Rat.cast_sum]
  exact ⟨Finset.sum_le_sum (fun n _ => (wheelLogTerm_rational_bounds n).1),
    Finset.sum_le_sum (fun n _ => (wheelLogTerm_rational_bounds n).2)⟩

theorem wheelCount_nat_eq_card (N : ℕ) :
    wheelCount (N:ℝ)=(((Finset.range N).filter (fun n => 0<n ∧ n.Coprime 6)).card:ℝ) := by
  rw [wheelCount_eq_card]
  simp only [contourBelow,Nat.ceil_natCast,Finset.filter_filter]

end
end TwinJacobsthal
