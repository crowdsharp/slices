import TwinJacobsthal.ArithmeticTwists

open scoped BigOperators
open ArithmeticFunction

namespace TwinJacobsthal
noncomputable section

/-- Squarefree-supported Euler coefficients, including the value one at n=1. -/
def contourSquarefreeWeight (A : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ((moebius : ArithmeticFunction ℝ).ppow 2).pmul (prodPrimeFactors A)

theorem contourSquarefreeWeight_multiplicative (A : ℕ → ℝ) :
    (contourSquarefreeWeight A).IsMultiplicative :=
  (isMultiplicative_moebius.intCast.ppow).pmul (IsMultiplicative.prodPrimeFactors A)

theorem contourSquarefreeWeight_apply (A : ℕ → ℝ) (n : ℕ) :
    contourSquarefreeWeight A n = if Squarefree n then ∏ p∈n.primeFactors,A p else 0 := by
  by_cases hn : n=0
  · subst n; simp
  have hmu : ((moebius n : ℤ) : ℝ)^2 = if Squarefree n then 1 else 0 := by
    exact_mod_cast (moebius_sq (n:=n))
  unfold contourSquarefreeWeight
  rw [pmul_apply,ppow_apply (by decide),intCoe_apply,prodPrimeFactors_apply hn,hmu]
  split_ifs <;> simp

theorem contourSquarefreeWeight_one (A : ℕ → ℝ) : contourSquarefreeWeight A 1=1 :=
  (contourSquarefreeWeight_multiplicative A).map_one

theorem contourSquarefreeWeight_prime (A : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    contourSquarefreeWeight A p=A p := by
  simp [contourSquarefreeWeight_apply,hp.squarefree,hp.primeFactors]

theorem contourSquarefreeWeight_prime_pow_ge_two (A : ℕ → ℝ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) : contourSquarefreeWeight A (p^(k+2))=0 := by
  rw [contourSquarefreeWeight_apply,if_neg]
  rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
  omega

def contourLinearInverse (w : ℕ → ℝ) : ArithmeticFunction ℝ :=
  arithmeticTwist w (moebius : ArithmeticFunction ℝ)

def contourLinearBase (w : ℕ → ℝ) : ArithmeticFunction ℝ :=
  arithmeticTwist w (zeta : ArithmeticFunction ℝ)

theorem contourLinearInverse_one (w : ℕ → ℝ) (h1 : w 1=1) :
    contourLinearInverse w 1=1 := by
  simp [contourLinearInverse,arithmeticTwist_apply,h1]

theorem contourLinearBase_square (w : ℕ → ℝ)
    (hw : ∀ m n,w (m*n)=w m*w n) :
    contourLinearBase w*contourLinearBase w=
      arithmeticTwist w (sigma 0 : ArithmeticFunction ℝ) := by
  unfold contourLinearBase
  rw [← arithmeticTwist_mul w hw]
  congr 1
  have h : (zeta*zeta : ArithmeticFunction ℕ)=sigma 0 := by
    simpa only [pow_zero_eq_zeta] using (zeta_mul_pow_eq_sigma (k:=0))
  simpa only [natCoe_mul] using congrArg (fun f : ArithmeticFunction ℕ => (f : ArithmeticFunction ℝ)) h

theorem contourLinearBase_inverse (w : ℕ → ℝ) (h1 : w 1=1)
    (hw : ∀ m n,w (m*n)=w m*w n) :
    contourLinearBase w*contourLinearInverse w=1 := by
  rw [contourLinearBase,contourLinearInverse,← arithmeticTwist_mul w hw]
  simp only [coe_zeta_mul_coe_moebius,arithmeticTwist_one w h1]

/-- Multiplication by the inverse linear Euler factor is a first difference
on positive prime powers. The weight need not be completely multiplicative here. -/
theorem contourLinearInverse_prime_difference (w : ℕ → ℝ) (h1 : w 1=1)
    (f : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (contourLinearInverse w*f) (p^(k+1))=f (p^(k+1))-w p*f (p^k) := by
  have hz (i : ℕ) : contourLinearInverse w (p^(i+1+1))=0 := by
    simp [contourLinearInverse,arithmeticTwist_apply,
      moebius_apply_prime_pow hp (by omega : i+1+1≠0),show i+1+1≠1 by omega]
  have hprime : contourLinearInverse w p= -w p := by
    simp [contourLinearInverse,arithmeticTwist_apply,moebius_apply_prime hp]
  rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun x y => contourLinearInverse w x*f y),Nat.sum_divisors_prime_pow hp,
    Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [hz,zero_mul,Finset.sum_const_zero,add_zero,zero_add,Nat.pow_zero,
    Nat.pow_one,Nat.div_one,contourLinearInverse_one w h1,one_mul,hprime]
  rw [Nat.pow_succ,Nat.mul_div_cancel _ hp.pos]
  ring

/-- The cubic kernel is constructed by two inverse-linear convolutions.
Its explicit prime-power coefficients below identify it with the paper's kernel. -/
def contourArithmeticKernel (w A : ℕ → ℝ) : ArithmeticFunction ℝ :=
  contourLinearInverse w*contourLinearInverse w*contourSquarefreeWeight A

theorem contourArithmeticKernel_multiplicative (w A : ℕ → ℝ) (h1 : w 1=1)
    (hw : ∀ m n,w (m*n)=w m*w n) : (contourArithmeticKernel w A).IsMultiplicative := by
  have hi := arithmeticTwist_multiplicative w h1 hw isMultiplicative_moebius.intCast
  exact (hi.mul hi).mul (contourSquarefreeWeight_multiplicative A)

theorem contourArithmeticKernel_convolution (w A : ℕ → ℝ) (h1 : w 1=1)
    (hw : ∀ m n,w (m*n)=w m*w n) :
    (contourLinearBase w*contourLinearBase w)*contourArithmeticKernel w A=
      contourSquarefreeWeight A := by
  unfold contourArithmeticKernel
  calc
    _ = (contourLinearBase w*contourLinearInverse w)*
        (contourLinearBase w*contourLinearInverse w)*contourSquarefreeWeight A := by ring
    _ = _ := by rw [contourLinearBase_inverse w h1 hw]; simp

theorem contourArithmeticKernel_one (w A : ℕ → ℝ) (h1 : w 1=1) :
    contourArithmeticKernel w A 1=1 := by
  simp [contourArithmeticKernel,mul_apply_one,contourLinearInverse_one w h1,
    contourSquarefreeWeight_one]

theorem contourArithmeticKernel_prime (w A : ℕ → ℝ) (h1 : w 1=1)
    {p : ℕ} (hp : p.Prime) : contourArithmeticKernel w A p=A p-2*w p := by
  have h := contourLinearInverse_prime_difference w h1
    (contourLinearInverse w*contourSquarefreeWeight A) hp 0
  have h' := contourLinearInverse_prime_difference w h1 (contourSquarefreeWeight A) hp 0
  simp only [Nat.zero_add,Nat.pow_one,Nat.pow_zero,mul_apply_one,
    contourLinearInverse_one w h1,contourSquarefreeWeight_one,mul_one,
    contourSquarefreeWeight_prime A hp] at h h'
  unfold contourArithmeticKernel
  rw [mul_assoc,h,h']
  ring

theorem contourArithmeticKernel_second_difference (w A : ℕ → ℝ) (h1 : w 1=1)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    contourArithmeticKernel w A (p^(k+2))=
      contourSquarefreeWeight A (p^(k+2))-2*w p*contourSquarefreeWeight A (p^(k+1))+
        (w p)^2*contourSquarefreeWeight A (p^k) := by
  unfold contourArithmeticKernel
  rw [mul_assoc,show k+2=(k+1)+1 by omega,
    contourLinearInverse_prime_difference w h1 _ hp (k+1),
    contourLinearInverse_prime_difference w h1 _ hp (k+1),
    contourLinearInverse_prime_difference w h1 _ hp k]
  ring

theorem contourArithmeticKernel_prime_square (w A : ℕ → ℝ) (h1 : w 1=1)
    {p : ℕ} (hp : p.Prime) : contourArithmeticKernel w A (p^2)=(w p)^2-2*w p*A p := by
  have h := contourArithmeticKernel_second_difference w A h1 hp 0
  simpa [contourSquarefreeWeight_prime_pow_ge_two A hp 0,
    contourSquarefreeWeight_prime A hp,contourSquarefreeWeight_one,sub_eq_add_neg,add_comm] using h

theorem contourArithmeticKernel_prime_cube (w A : ℕ → ℝ) (h1 : w 1=1)
    {p : ℕ} (hp : p.Prime) : contourArithmeticKernel w A (p^3)=(w p)^2*A p := by
  have h := contourArithmeticKernel_second_difference w A h1 hp 1
  simpa [contourSquarefreeWeight_prime_pow_ge_two A hp 1,
    contourSquarefreeWeight_prime_pow_ge_two A hp 0,contourSquarefreeWeight_prime A hp] using h

theorem contourArithmeticKernel_prime_pow_ge_four (w A : ℕ → ℝ) (h1 : w 1=1)
    {p : ℕ} (hp : p.Prime) (k : ℕ) : contourArithmeticKernel w A (p^(k+4))=0 := by
  have h := contourArithmeticKernel_second_difference w A h1 hp (k+2)
  have h3 : k+2+1=(k+1)+2 := by omega
  simpa only [h3,contourSquarefreeWeight_prime_pow_ge_two A hp (k+2),
    contourSquarefreeWeight_prime_pow_ge_two A hp (k+1),
    contourSquarefreeWeight_prime_pow_ge_two A hp k,mul_zero,sub_zero,add_zero,
    show k+2+2=k+4 by omega] using h

end
end TwinJacobsthal
