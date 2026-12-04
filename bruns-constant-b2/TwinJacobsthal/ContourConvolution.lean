import TwinJacobsthal.ContourArithmeticKernel
import TwinJacobsthal.GoldbachResidueSets

open scoped BigOperators
open ArithmeticFunction

namespace TwinJacobsthal
noncomputable section

def gContourPrimeWeight (p : ℕ) : ℝ := 2/((p:ℝ)-2)

def gContourArithmetic : ArithmeticFunction ℝ :=
  restrictSix (contourSquarefreeWeight gContourPrimeWeight)
def gContourCorrection : ArithmeticFunction ℝ :=
  restrictSix (contourArithmeticKernel reciprocalWeight gContourPrimeWeight)
def d6Arithmetic : ArithmeticFunction ℝ := restrictSix (sigma 0)
def t6Arithmetic : ArithmeticFunction ℝ :=
  restrictSix (arithmeticTwist reciprocalWeight (sigma 0))

theorem gContourArithmetic_apply (n : ℕ) :
    gContourArithmetic n = if n.Coprime 6 ∧ Squarefree n then
      ∏ p∈n.primeFactors,2/((p:ℝ)-2) else 0 := by
  simp only [gContourArithmetic,restrictSix_apply,contourSquarefreeWeight_apply,
    gContourPrimeWeight]
  split_ifs <;> simp_all

theorem t6Arithmetic_apply (n : ℕ) :
    t6Arithmetic n = if n.Coprime 6 then (n.divisors.card:ℝ)/(n:ℝ) else 0 := by
  simp [t6Arithmetic,restrictSix_apply,arithmeticTwist_apply,reciprocalWeight,
    sigma_zero_apply,div_eq_mul_inv,mul_comm]

theorem gContourCorrection_multiplicative : gContourCorrection.IsMultiplicative :=
  restrictSix_multiplicative (contourArithmeticKernel_multiplicative _ _
    reciprocalWeight_one reciprocalWeight_mul)

theorem gContourCorrection_one : gContourCorrection 1=1 :=
  gContourCorrection_multiplicative.map_one

theorem gContourCorrection_eq_zero {n : ℕ} (hn : ¬n.Coprime 6) :
    gContourCorrection n=0 := by simp [gContourCorrection,restrictSix_apply,hn]

theorem gContourArithmetic_convolution : t6Arithmetic*gContourCorrection=gContourArithmetic := by
  have h := contourArithmeticKernel_convolution reciprocalWeight gContourPrimeWeight
    reciprocalWeight_one reciprocalWeight_mul
  rw [contourLinearBase_square _ reciprocalWeight_mul] at h
  simpa only [t6Arithmetic,gContourCorrection,gContourArithmetic,restrictSix_mul] using
    congrArg restrictSix h

theorem gContourCorrection_prime {p : ℕ} (hp : p.Prime) (h5 : 5≤p) :
    gContourCorrection p=4/((p:ℝ)*((p:ℝ)-2)) := by
  rw [gContourCorrection,restrictSix_apply,if_pos (prime_coprime_six_of_ge_five hp h5),
    contourArithmeticKernel_prime _ _ reciprocalWeight_one hp]
  have h : (p:ℝ)-2≠0 := by
    have : (5:ℝ)≤p := by exact_mod_cast h5
    linarith
  have hp0 : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
  unfold gContourPrimeWeight reciprocalWeight
  field_simp
  ring

theorem gContourCorrection_prime_square {p : ℕ} (hp : p.Prime) (h5 : 5≤p) :
    gContourCorrection (p^2)= -(3*(p:ℝ)+2)/((p:ℝ)^2*((p:ℝ)-2)) := by
  rw [gContourCorrection,restrictSix_apply,
    if_pos ((prime_coprime_six_of_ge_five hp h5).pow_left 2),
    contourArithmeticKernel_prime_square _ _ reciprocalWeight_one hp]
  have h : (p:ℝ)-2≠0 := by
    have : (5:ℝ)≤p := by exact_mod_cast h5
    linarith
  have hp0 : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
  unfold gContourPrimeWeight reciprocalWeight
  field_simp
  ring

theorem gContourCorrection_prime_cube {p : ℕ} (hp : p.Prime) (h5 : 5≤p) :
    gContourCorrection (p^3)=2/((p:ℝ)^2*((p:ℝ)-2)) := by
  rw [gContourCorrection,restrictSix_apply,
    if_pos ((prime_coprime_six_of_ge_five hp h5).pow_left 3),
    contourArithmeticKernel_prime_cube _ _ reciprocalWeight_one hp]
  simp [gContourPrimeWeight,reciprocalWeight,div_eq_mul_inv,mul_pow]
  ring

theorem gContourCorrection_prime_pow_ge_four {p : ℕ} (hp : p.Prime) (k : ℕ) :
    gContourCorrection (p^(k+4))=0 := by
  simp [gContourCorrection,restrictSix_apply,
    contourArithmeticKernel_prime_pow_ge_four _ _ reciprocalWeight_one hp]

end
end TwinJacobsthal
