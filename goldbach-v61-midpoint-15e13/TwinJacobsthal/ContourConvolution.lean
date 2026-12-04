import TwinJacobsthal.ContourArithmeticKernel
import TwinJacobsthal.GoldbachResidueSets

open scoped BigOperators
open ArithmeticFunction

namespace TwinJacobsthal
noncomputable section

/-- The squarefree local factors from the paper's Q₆ and G₂ sums. -/
def qContourPrimeWeight (p : ℕ) : ℝ := 2*((p:ℝ)+1)/((p:ℝ)-2)
def gContourPrimeWeight (p : ℕ) : ℝ := 2/((p:ℝ)-2)

def qContourArithmetic : ArithmeticFunction ℝ :=
  restrictSix (contourSquarefreeWeight qContourPrimeWeight)
def gContourArithmetic : ArithmeticFunction ℝ :=
  restrictSix (contourSquarefreeWeight gContourPrimeWeight)
def qContourCorrection : ArithmeticFunction ℝ :=
  restrictSix (contourArithmeticKernel (fun _ => 1) qContourPrimeWeight)
def gContourCorrection : ArithmeticFunction ℝ :=
  restrictSix (contourArithmeticKernel reciprocalWeight gContourPrimeWeight)
def d6Arithmetic : ArithmeticFunction ℝ := restrictSix (sigma 0)
def t6Arithmetic : ArithmeticFunction ℝ :=
  restrictSix (arithmeticTwist reciprocalWeight (sigma 0))

theorem qContourArithmetic_apply (n : ℕ) :
    qContourArithmetic n = if n.Coprime 6 ∧ Squarefree n then
      ∏ p∈n.primeFactors,2*((p:ℝ)+1)/((p:ℝ)-2) else 0 := by
  simp only [qContourArithmetic,restrictSix_apply,contourSquarefreeWeight_apply,
    qContourPrimeWeight]
  split_ifs <;> simp_all

theorem gContourArithmetic_apply (n : ℕ) :
    gContourArithmetic n = if n.Coprime 6 ∧ Squarefree n then
      ∏ p∈n.primeFactors,2/((p:ℝ)-2) else 0 := by
  simp only [gContourArithmetic,restrictSix_apply,contourSquarefreeWeight_apply,
    gContourPrimeWeight]
  split_ifs <;> simp_all

theorem d6Arithmetic_apply (n : ℕ) :
    d6Arithmetic n = if n.Coprime 6 then (n.divisors.card:ℝ) else 0 := by
  simp [d6Arithmetic,restrictSix_apply,sigma_zero_apply]

theorem t6Arithmetic_apply (n : ℕ) :
    t6Arithmetic n = if n.Coprime 6 then (n.divisors.card:ℝ)/(n:ℝ) else 0 := by
  simp [t6Arithmetic,restrictSix_apply,arithmeticTwist_apply,reciprocalWeight,
    sigma_zero_apply,div_eq_mul_inv,mul_comm]

theorem qContourCorrection_multiplicative : qContourCorrection.IsMultiplicative :=
  restrictSix_multiplicative (contourArithmeticKernel_multiplicative _ _ rfl (by intros; norm_num))
theorem gContourCorrection_multiplicative : gContourCorrection.IsMultiplicative :=
  restrictSix_multiplicative (contourArithmeticKernel_multiplicative _ _
    reciprocalWeight_one reciprocalWeight_mul)

theorem qContourCorrection_one : qContourCorrection 1=1 :=
  qContourCorrection_multiplicative.map_one
theorem gContourCorrection_one : gContourCorrection 1=1 :=
  gContourCorrection_multiplicative.map_one

theorem qContourCorrection_eq_zero {n : ℕ} (hn : ¬n.Coprime 6) :
    qContourCorrection n=0 := by simp [qContourCorrection,restrictSix_apply,hn]
theorem gContourCorrection_eq_zero {n : ℕ} (hn : ¬n.Coprime 6) :
    gContourCorrection n=0 := by simp [gContourCorrection,restrictSix_apply,hn]

/-- Exact coefficient identity; multiplication is Dirichlet convolution. -/
theorem qContourArithmetic_convolution : d6Arithmetic*qContourCorrection=qContourArithmetic := by
  have h := contourArithmeticKernel_convolution (fun _ => 1) qContourPrimeWeight rfl
    (by intros; norm_num)
  rw [contourLinearBase_square _ (by intros; norm_num),arithmeticTwist_const_one] at h
  simpa only [d6Arithmetic,qContourCorrection,qContourArithmetic,restrictSix_mul] using
    congrArg restrictSix h

theorem gContourArithmetic_convolution : t6Arithmetic*gContourCorrection=gContourArithmetic := by
  have h := contourArithmeticKernel_convolution reciprocalWeight gContourPrimeWeight
    reciprocalWeight_one reciprocalWeight_mul
  rw [contourLinearBase_square _ reciprocalWeight_mul] at h
  simpa only [t6Arithmetic,gContourCorrection,gContourArithmetic,restrictSix_mul] using
    congrArg restrictSix h

/-- All prime powers in the two cubic Euler factors, including the wheel restriction. -/
theorem qContourCorrection_prime {p : ℕ} (hp : p.Prime) (h5 : 5≤p) :
    qContourCorrection p=6/((p:ℝ)-2) := by
  rw [qContourCorrection,restrictSix_apply,if_pos (prime_coprime_six_of_ge_five hp h5),
    contourArithmeticKernel_prime _ _ rfl hp]
  have h : (p:ℝ)-2≠0 := by
    have : (5:ℝ)≤p := by exact_mod_cast h5
    linarith
  unfold qContourPrimeWeight
  field_simp
  ring

theorem qContourCorrection_prime_square {p : ℕ} (hp : p.Prime) (h5 : 5≤p) :
    qContourCorrection (p^2)= -(3*(p:ℝ)+6)/((p:ℝ)-2) := by
  have hc := (prime_coprime_six_of_ge_five hp h5).pow_left 2
  rw [qContourCorrection,restrictSix_apply,if_pos hc,
    contourArithmeticKernel_prime_square _ _ rfl hp]
  have h : (p:ℝ)-2≠0 := by
    have : (5:ℝ)≤p := by exact_mod_cast h5
    linarith
  unfold qContourPrimeWeight
  field_simp
  ring

theorem qContourCorrection_prime_cube {p : ℕ} (hp : p.Prime) (h5 : 5≤p) :
    qContourCorrection (p^3)= (2*(p:ℝ)+2)/((p:ℝ)-2) := by
  rw [qContourCorrection,restrictSix_apply,
    if_pos ((prime_coprime_six_of_ge_five hp h5).pow_left 3),
    contourArithmeticKernel_prime_cube _ _ rfl hp]
  unfold qContourPrimeWeight
  ring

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

theorem qContourCorrection_prime_pow_ge_four {p : ℕ} (hp : p.Prime) (k : ℕ) :
    qContourCorrection (p^(k+4))=0 := by
  simp [qContourCorrection,restrictSix_apply,contourArithmeticKernel_prime_pow_ge_four (fun _ => 1) qContourPrimeWeight rfl hp]

theorem gContourCorrection_prime_pow_ge_four {p : ℕ} (hp : p.Prime) (k : ℕ) :
    gContourCorrection (p^(k+4))=0 := by
  simp [gContourCorrection,restrictSix_apply,
    contourArithmeticKernel_prime_pow_ge_four _ _ reciprocalWeight_one hp]

end
end TwinJacobsthal
