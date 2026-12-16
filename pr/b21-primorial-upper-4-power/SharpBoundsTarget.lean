/- CrowdSharp Record #4563 | b21-hassani-log-primorial-upper = θ(x) > 337/400 x for x ≥ 101 (exact: 337/400)
   Contributor: CrazyChao (solver)
   Offsite credit: N/A | Source: N/A
   Reference: https://github.com/crowdsharp/slices/tree/main/ha/b21-hassani-log-primorial-upper
   SHA-256: 947a7505d29944c09171b9cad995fcf9fde11740cd2b7a6f1b7b5c79612305ea
-/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/- @donor: rounded-dyadic-log-upper | Bound d log p by an integer bit-length times any rational upper bound on log 2, with symbolic d and p. -/
section CrowdSharpDonor

theorem crowdsharp_rounded_dyadic_log_upper (p d : ℕ) (hp : 0 < p) (U : ℝ)
    (hU : Real.log 2 ≤ U) :
    (d : ℝ) * Real.log (p : ℝ) ≤ (Nat.log2 (p ^ d) + 1 : ℕ) * U := by
  have hn : p ^ d < 2 ^ ((p ^ d).log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num : (1 : ℕ) < 2) (p ^ d)
  have hr : (p : ℝ) ^ d ≤ (2 : ℝ) ^ ((p ^ d).log2 + 1) := by exact_mod_cast hn.le
  calc
    _ = Real.log ((p : ℝ) ^ d) := (Real.log_pow _ _).symm
    _ ≤ Real.log ((2 : ℝ) ^ ((p ^ d).log2 + 1)) :=
      Real.log_le_log (pow_pos (by exact_mod_cast hp) _) hr
    _ = (Nat.log2 (p ^ d) + 1 : ℕ) * Real.log 2 := Real.log_pow _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg _)

example : (7 : ℝ) * Real.log 3 ≤ (12 : ℝ) := by
  have h := crowdsharp_rounded_dyadic_log_upper 3 7 (by norm_num) 1
    (by linarith [Real.log_two_lt_d9])
  norm_num at h
  exact h

end CrowdSharpDonor
/- @end_donor -/

/- @donor: dyadic-atanh-log-brackets | Bound any positive real logarithm by dyadic normalization and a finite atanh series with rational remainder. -/
section CrowdSharpDonor

theorem crowdsharp_log_dyadic_atanh {y t l u : ℝ} (k N : ℕ)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hy : y = 2 ^ k * ((1 + t) / (1 - t)))
    (hl : l ≤ Real.log 2) (hu : Real.log 2 ≤ u) :
    let S := ∑ i ∈ Finset.range N, t ^ (2 * i + 1) / (2 * i + 1)
    k * l + 2 * S ≤ Real.log y ∧
      Real.log y ≤ k * u + 2 * (S + t ^ (2 * N + 1) / (1 - t ^ 2)) := by
  have hn : (1 + t) / (1 - t) ≠ 0 :=
    (div_pos (by linarith) (by linarith)).ne'
  have hlog : Real.log y = k * Real.log 2 + Real.log ((1 + t) / (1 - t)) := by
    rw [hy, Real.log_mul (by positivity) hn, Real.log_pow]
  have hlow := Real.sum_range_le_log_div ht0 ht1 N
  have hupp := Real.log_div_le_sum_range_add ht0 ht1 N
  have hkl := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)
  have hku := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k)
  dsimp only
  rw [hlog]
  exact ⟨by linarith, by linarith⟩

example :
    (2 / 3 : ℝ) ≤ Real.log (2 : ℝ) := by
  have h := crowdsharp_log_dyadic_atanh (y := 2) (t := 1 / 3)
    (l := 0) (u := 1) 0 1 (by norm_num) (by norm_num) (by norm_num)
    (Real.log_nonneg (by norm_num)) (by linarith [Real.log_two_lt_d9])
  convert h.1 using 1 <;> norm_num [Finset.sum_range_succ]

end CrowdSharpDonor
/- @end_donor -/


section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.PrimeChebyshevV28
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- Chebyshev's theta function at a natural endpoint. -/
def primeThetaNat (n : ℕ) : ℝ :=
  ∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)

theorem primeThetaNat_eq_log_primorial (n : ℕ) :
    primeThetaNat n=Real.log (_root_.primorial n:ℝ) := by
  unfold primeThetaNat _root_.primorial
  rw [Nat.cast_prod,Real.log_prod]
  intro p hp
  exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero

/-- An unconditional linear Chebyshev estimate, derived from the proved
_root_.primorial inequality and valid at every natural endpoint. -/
theorem primeThetaNat_le (n : ℕ) : primeThetaNat n ≤ (n:ℝ)*Real.log 4 := by
  rw [primeThetaNat_eq_log_primorial]
  have hp : (0:ℝ) < _root_.primorial n := by exact_mod_cast _root_.primorial_pos n
  have hb : (_root_.primorial n:ℝ) ≤ (4:ℝ)^n := by exact_mod_cast _root_.primorial_le_four_pow n
  exact (Real.log_le_log hp hb).trans_eq (Real.log_pow 4 n)
end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.PrimeWeightedSumV28
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- The first term of Legendre's factorial valuation formula. -/
theorem prime_div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n/p ≤ (Nat.factorial n).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp
  apply (hp.pow_dvd_factorial_iff (b := Nat.log p n+2) (by omega)).mpr
  have h := Finset.single_le_sum (fun i (_ : i ∈ Finset.Ico 1 (Nat.log p n+2)) =>
    Nat.zero_le (n/p^i)) (show 1 ∈ Finset.Ico 1 (Nat.log p n+2) by simp)
  simpa using h

/-- Prime logarithms weighted by the first factorial multiplicity fit below
log(n!), with no unproved estimate of the von Mangoldt function. -/
theorem prime_floor_log_sum_le_factorial (n : ℕ) :
    (∑ p∈(Finset.range (n+1)).filter Nat.Prime,((n/p:ℕ):ℝ)*Real.log (p:ℝ)) ≤
      Real.log (Nat.factorial n:ℝ) := by
  have he : (Nat.factorial n).factorization.support =
      (Finset.range (n+1)).filter Nat.Prime := by
    ext p
    simp only [Nat.support_factorization,Nat.mem_primeFactors,Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨hp,hpd,_⟩
      exact ⟨by have := hp.dvd_factorial.mp hpd; omega,hp⟩
    · rintro ⟨hpn,hp⟩
      exact ⟨hp,hp.dvd_factorial.mpr (by omega),Nat.factorial_ne_zero n⟩
  rw [Real.log_nat_eq_sum_factorization,Finsupp.sum,he]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast prime_div_le_factorization_factorial hprime n
  · exact Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)

/-- An elementary global weighted-prime estimate. Its constant is explicit,
and the assertion is valid at every positive natural endpoint. -/
theorem prime_weighted_sum_le_log_add (n : ℕ) (hn : 0 < n) :
    (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ)+Real.log 4 := by
  have hpoint : ∀ p∈(Finset.range (n+1)).filter Nat.Prime,
      (n:ℝ)*(Real.log (p:ℝ)/(p:ℝ)) ≤ ((n/p:ℕ):ℝ)*Real.log (p:ℝ)+Real.log (p:ℝ) := by
    intro p hp
    have hprime := (Finset.mem_filter.mp hp).2
    have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
    have hdiv : (n:ℝ)/(p:ℝ) ≤ ((n/p:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ hp0).mpr
      have h := Nat.div_add_mod n p
      have hr := Nat.mod_lt n hprime.pos
      have hh : n ≤ (n/p+1)*p := by nlinarith
      exact_mod_cast hh
    have hm := mul_le_mul_of_nonneg_right hdiv
      (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hprime.one_lt.le))
    convert hm using 1 <;> ring
  have hsum := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hsum
  have hf := prime_floor_log_sum_le_factorial n
  have ht := primeThetaNat_le n
  change (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)) ≤ (n:ℝ)*Real.log 4 at ht
  have hfact : Real.log (Nat.factorial n:ℝ) ≤ (n:ℝ)*Real.log (n:ℝ) := by
    have hp : (0:ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
    have hpow : (Nat.factorial n:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    exact (Real.log_le_log hp hpow).trans_eq (Real.log_pow (n:ℝ) n)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  apply (mul_le_mul_iff_right₀ hn0).mp
  nlinarith
end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.PrimeFactorialLowerV28
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- The elementary lower Stirling inequality with its endpoint +1 retained. -/
theorem log_factorial_lower (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)*Real.log (n:ℝ)-(n:ℝ)+1 ≤ Real.log (Nat.factorial n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hs : (0:ℝ) < n+1 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos hs hn0)
    rw [Real.log_div hs.ne' hn0.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hn0.le
    have he : (n:ℝ)*(((n:ℝ)+1)/(n:ℝ)-1)=1 := by field_simp <;> ring
    rw [he] at hm
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity)
      (by exact_mod_cast Nat.factorial_ne_zero n),Nat.cast_add,Nat.cast_one]
    nlinarith

/-- The full geometric tail in Legendre's formula bounds every factorial
prime exponent, uniformly in the endpoint. -/
theorem prime_factorization_factorial_le_div_pred {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.factorial n).factorization p ≤ n/(p-1) := by
  have hd := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mpr
    (le_refl ((Nat.factorial n).factorization p))
  have hs := (hp.pow_dvd_factorial_iff (b:=Nat.log p n+1) (by omega)).mp hd
  exact hs.trans (Nat.geom_sum_Ico_le hp.two_le n (Nat.log p n+1))

theorem factorial_prime_support (n : ℕ) : (Nat.factorial n).factorization.support =
    (Finset.range (n+1)).filter Nat.Prime := by
  ext p
  simp only [Nat.support_factorization,Nat.mem_primeFactors,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hp,hpd,_⟩
    exact ⟨by have := hp.dvd_factorial.mp hpd; omega,hp⟩
  · rintro ⟨hpn,hp⟩
    exact ⟨hp,hp.dvd_factorial.mpr (by omega),Nat.factorial_ne_zero n⟩

/-- All prime powers in the factorial are accounted for by 1/(p-1). -/
theorem log_factorial_le_prime_geometric_sum (n : ℕ) :
    Real.log (Nat.factorial n:ℝ) ≤
      (n:ℝ)*(∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/((p:ℝ)-1)) := by
  rw [Real.log_nat_eq_sum_factorization,Finsupp.sum,factorial_prime_support,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2
  have hp1 : 1 ≤ p := hprime.one_lt.le
  have hp0 : (0:ℝ) < (p:ℝ)-1 := by
    have h : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
    linarith
  have hv : ((Nat.factorial n).factorization p:ℝ) ≤ (n:ℝ)/((p:ℝ)-1) := by
    have hnat := prime_factorization_factorial_le_div_pred hprime n
    have hd : (n/(p-1))*(p-1) ≤ n := Nat.div_mul_le_self n (p-1)
    apply (le_div_iff₀ hp0).mpr
    have hh : (Nat.factorial n).factorization p*(p-1) ≤ n :=
      (Nat.mul_le_mul_right (p-1) hnat).trans hd
    exact_mod_cast hh
  have hm := mul_le_mul_of_nonneg_right hv
    (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp1))
  convert hm using 1 <;> ring
end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.PrimeFactorialUpperV216
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- The upper elementary Stirling inequality saves one in the weighted
prime discrepancy, up to an explicit decaying endpoint term. -/
theorem log_factorial_upper (n : ℕ) (hn : 1 ≤ n) :
    Real.log (Nat.factorial n:ℝ) ≤ (n:ℝ)*Real.log (n:ℝ)-(n:ℝ)+1+Real.log (n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hs : (0:ℝ) < n+1 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos hn0 hs)
    rw [Real.log_div hn0.ne' hs.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hs.le
    have he : ((n:ℝ)+1)*((n:ℝ)/((n:ℝ)+1)-1) = -1 := by field_simp <;> ring
    rw [he] at hm
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity)
      (by exact_mod_cast Nat.factorial_ne_zero n),Nat.cast_add,Nat.cast_one]
    nlinarith

theorem prime_weighted_sum_upper_refined (n : ℕ) (hn : 1 ≤ n) :
    (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ)+Real.log 4-1+(Real.log (n:ℝ)+1)/(n:ℝ) := by
  have hpoint : ∀ p∈(Finset.range (n+1)).filter Nat.Prime,
      (n:ℝ)*(Real.log (p:ℝ)/(p:ℝ)) ≤ ((n/p:ℕ):ℝ)*Real.log (p:ℝ)+Real.log (p:ℝ) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hdiv : (n:ℝ)/(p:ℝ) ≤ ((n/p:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ (by exact_mod_cast hp'.pos : (0:ℝ) < p)).mpr
      have hr := Nat.mod_lt n hp'.pos
      have hd := Nat.div_add_mod n p
      have hh : n ≤ (n/p+1)*p := by nlinarith
      exact_mod_cast hh
    have h := mul_le_mul_of_nonneg_right hdiv
      (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp'.one_lt.le))
    convert h using 1 <;> ring
  have hs := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hs
  have hf := (prime_floor_log_sum_le_factorial n).trans (log_factorial_upper n hn)
  have ht := primeThetaNat_le n
  change (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)) ≤ (n:ℝ)*Real.log 4 at ht
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (n:ℝ)*((Real.log (n:ℝ)+1)/(n:ℝ))=Real.log (n:ℝ)+1 := by field_simp
  apply (mul_le_mul_iff_right₀ hn0).mp
  nlinarith

/-- Elementary monotonicity of the factorial endpoint correction. -/
theorem prime_weighted_endpoint_antitone {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (Real.log b+1)/b ≤ (Real.log a+1)/a := by
  have ha0 : 0 < a := by linarith
  have hb0 := ha0.trans_le hab
  have hl := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at hl
  have hm := mul_le_mul_of_nonneg_left hl ha0.le
  have he : a*(b/a-1)=b-a := by field_simp <;> ring
  rw [he] at hm
  have hpos := mul_nonneg (sub_nonneg.mpr hab) (Real.log_nonneg ha)
  apply (div_le_div_iff₀ hb0 ha0).mpr
  nlinarith

end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.PrimePsiFactorialV215
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

def primePsiNat (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (n+1), ArithmeticFunction.vonMangoldt d

theorem primePsiNat_nonneg (n : ℕ) : 0≤primePsiNat n :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem primeThetaNat_le_primePsiNat (n : ℕ) : primeThetaNat n≤primePsiNat n := by
  unfold primeThetaNat primePsiNat
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro d hd
  by_cases hp : d.Prime
  · simp [hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp only [hp,ite_false]
    exact ArithmeticFunction.vonMangoldt_nonneg

theorem factorial_log_sum_range (n : ℕ) :
    Real.log (n.factorial:ℝ)=∑ i ∈ Finset.range n, Real.log ((i+1:ℕ):ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity)
      (by exact_mod_cast Nat.factorial_ne_zero n),Finset.sum_range_succ,ih]
    ring

theorem divisors_filter_big_range {i n : ℕ} (hi : i<n) :
    (Finset.range (n+1)).filter (fun d => d∣i+1)=(i+1).divisors := by
  ext d
  simp only [Finset.mem_filter,Finset.mem_range,Nat.mem_divisors]
  constructor
  · intro h
    exact ⟨h.2,by omega⟩
  · intro h
    have := Nat.le_of_dvd (show 0 < i+1 by omega) h.1
    exact ⟨by omega,h.1⟩

/-- Legendre's factorial identity expressed as a sum over prime powers. -/
theorem primePsi_factorial_identity (n : ℕ) :
    Real.log (n.factorial:ℝ)=
      ∑ d ∈ Finset.range (n+1), ((n/d:ℕ):ℝ)*ArithmeticFunction.vonMangoldt d := by
  calc
    _=∑ i ∈ Finset.range n, ∑ d ∈ (i+1).divisors, ArithmeticFunction.vonMangoldt d := by
      rw [factorial_log_sum_range]
      simp only [ArithmeticFunction.vonMangoldt_sum]
    _=∑ i ∈ Finset.range n, ∑ d ∈ Finset.range (n+1),
        if d∣i+1 then ArithmeticFunction.vonMangoldt d else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← divisors_filter_big_range (Finset.mem_range.mp hi),Finset.sum_filter]
    _=∑ d ∈ Finset.range (n+1), ∑ i ∈ Finset.range n,
        if d∣i+1 then ArithmeticFunction.vonMangoldt d else 0 := Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter,Finset.sum_const,Nat.card_multiples]
      simp only [nsmul_eq_mul]

theorem primePsi_factorial_extended {n N : ℕ} (hn : n≤N) :
    Real.log (n.factorial:ℝ)=
      ∑ d ∈ Finset.range (N+1), ((n/d:ℕ):ℝ)*ArithmeticFunction.vonMangoldt d := by
  rw [primePsi_factorial_identity]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro d hd hdn
  have hnd : n<d := by simp only [Finset.mem_range] at hdn; omega
  rw [Nat.div_eq_of_lt hnd]
  simp

end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.PrimeThirtyFloorV215
set_option autoImplicit false
namespace JacobsthalFormal

def primeThirtyFloor (n : ℕ) : ℤ :=
  (n:ℤ)+(n/30:ℕ)-(n/2:ℕ)-(n/3:ℕ)-(n/5:ℕ)

theorem primeThirtyFloor_periodic (n : ℕ) : primeThirtyFloor n=primeThirtyFloor (n%30) := by
  unfold primeThirtyFloor
  omega

theorem primeThirtyFloor_bounds (n : ℕ) : 0≤primeThirtyFloor n ∧ primeThirtyFloor n≤1 := by
  rw [primeThirtyFloor_periodic]
  have h : n%30<30 := Nat.mod_lt _ (by decide)
  interval_cases n%30 <;> norm_num [primeThirtyFloor]

theorem primeThirtyFloor_one {n : ℕ} (hn : 1≤n) (hn6 : n<6) : primeThirtyFloor n=1 := by
  interval_cases n <;> norm_num [primeThirtyFloor]

end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.PrimeThirtyIdentityV215
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

def primeThirtyFactorial (n : ℕ) : ℝ :=
  Real.log (n.factorial:ℝ)+Real.log ((n/30).factorial:ℝ)-
    Real.log ((n/2).factorial:ℝ)-Real.log ((n/3).factorial:ℝ)-Real.log ((n/5).factorial:ℝ)

theorem primeThirtyFactorial_identity (n : ℕ) :
    primeThirtyFactorial n=∑ d ∈ Finset.range (n+1),
      (primeThirtyFloor (n/d):ℝ)*ArithmeticFunction.vonMangoldt d := by
  unfold primeThirtyFactorial
  rw [primePsi_factorial_identity,
    primePsi_factorial_extended (Nat.div_le_self n 30),
    primePsi_factorial_extended (Nat.div_le_self n 2),
    primePsi_factorial_extended (Nat.div_le_self n 3),
    primePsi_factorial_extended (Nat.div_le_self n 5)]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hdiv (k : ℕ) : n/k/d=n/d/k := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm k d]
  simp only [hdiv,primeThirtyFloor,Int.cast_sub,Int.cast_add,Int.cast_natCast]
  ring

theorem primeThirtyFactorial_nonneg (n : ℕ) : 0≤primeThirtyFactorial n := by
  rw [primeThirtyFactorial_identity]
  apply Finset.sum_nonneg
  intro d hd
  exact mul_nonneg (by exact_mod_cast (primeThirtyFloor_bounds (n/d)).1) ArithmeticFunction.vonMangoldt_nonneg

theorem primeThirtyFactorial_le_psi (n : ℕ) : primeThirtyFactorial n≤primePsiNat n := by
  rw [primeThirtyFactorial_identity]
  apply Finset.sum_le_sum
  intro d hd
  have h : (primeThirtyFloor (n/d):ℝ)≤1 := by exact_mod_cast (primeThirtyFloor_bounds (n/d)).2
  simpa using mul_le_mul_of_nonneg_right h (ArithmeticFunction.vonMangoldt_nonneg (n := d))

theorem primeThirtyFloor_div_one {n d : ℕ} (hd : n/6<d) (hdn : d≤n) :
    primeThirtyFloor (n/d)=1 := by
  have hd0 : 0<d := by omega
  apply primeThirtyFloor_one
  · exact (Nat.le_div_iff_mul_le hd0).mpr (by simpa using hdn)
  · apply (Nat.div_lt_iff_lt_mul hd0).mpr
    omega

theorem primePsiNat_sixth_recurrence (n : ℕ) :
    primePsiNat n≤primeThirtyFactorial n+primePsiNat (n/6) := by
  have hf : (Finset.range (n+1)).filter (fun d => d≤n/6)=Finset.range (n/6+1) := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_range]
    have := Nat.div_le_self n 6
    omega
  have he : primePsiNat (n/6)=∑ d ∈ Finset.range (n+1),
      if d≤n/6 then ArithmeticFunction.vonMangoldt d else 0 := by
    rw [← Finset.sum_filter,hf]
    rfl
  rw [primeThirtyFactorial_identity,he,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  by_cases hsmall : d≤n/6
  · rw [if_pos hsmall]
    have h : 0≤(primeThirtyFloor (n/d):ℝ)*ArithmeticFunction.vonMangoldt d :=
      mul_nonneg (by exact_mod_cast (primeThirtyFloor_bounds (n/d)).1) ArithmeticFunction.vonMangoldt_nonneg
    linarith
  · rw [if_neg hsmall,primeThirtyFloor_div_one (by omega) (by have := Finset.mem_range.mp hd; omega)]
    simp

/-- An exact two-sided comparison, with no asymptotic or distributional assumption. -/
theorem primeThirtyFactorial_sandwich (n : ℕ) :
    primePsiNat n-primePsiNat (n/6)≤primeThirtyFactorial n ∧ primeThirtyFactorial n≤primePsiNat n :=
  ⟨by have := primePsiNat_sixth_recurrence n; linarith,primeThirtyFactorial_le_psi n⟩

end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.PrimeFactorialRealV215
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

def factorialMain (x : ℝ) : ℝ := x*Real.log x-x

theorem factorialMain_difference_bounds {a b : ℝ} (ha : 1≤a) (hab : a≤b) :
    0≤factorialMain b-factorialMain a ∧
      factorialMain b-factorialMain a≤(b-a)*Real.log b := by
  have ha0 : 0<a := by linarith
  have hb0 : 0<b := ha0.trans_le hab
  have h1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have h2 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  rw [Real.log_div hb0.ne' ha0.ne'] at h1
  rw [Real.log_div ha0.ne' hb0.ne'] at h2
  have h1' := mul_le_mul_of_nonneg_left h1 ha0.le
  have h2' := mul_le_mul_of_nonneg_left h2 hb0.le
  have e1 : a*(b/a-1)=b-a := by field_simp <;> ring
  have e2 : b*(a/b-1)=a-b := by field_simp <;> ring
  rw [e1] at h1'
  rw [e2] at h2'
  have hp := mul_nonneg (sub_nonneg.mpr hab) (Real.log_nonneg ha)
  unfold factorialMain
  constructor <;> nlinarith

/-- Real-input Stirling bounds, with the complete floor discrepancy retained. -/
theorem log_factorial_floor_bounds {x : ℝ} (hx : 1≤x) :
    factorialMain x+1-Real.log x≤Real.log (Nat.factorial ⌊x⌋₊:ℝ) ∧
    Real.log (Nat.factorial ⌊x⌋₊:ℝ)≤factorialMain x+1+Real.log x := by
  have hn : 1≤⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hnR : (1:ℝ)≤⌊x⌋₊ := by exact_mod_cast hn
  have hnx := Nat.floor_le (by linarith : 0≤x)
  have hgap := Nat.lt_floor_add_one x
  obtain ⟨hF0,hF⟩ := factorialMain_difference_bounds hnR hnx
  have hl := log_factorial_lower ⌊x⌋₊ hn
  have hu := log_factorial_upper ⌊x⌋₊ hn
  have hlog := Real.log_le_log (by linarith : (0:ℝ)<⌊x⌋₊) hnx
  have hgaplog : (x-(⌊x⌋₊:ℝ))*Real.log x≤Real.log x := by
    have h := mul_le_mul_of_nonneg_right (show x-(⌊x⌋₊:ℝ)≤1 by linarith) (Real.log_nonneg hx)
    simpa using h
  unfold factorialMain at *
  constructor <;> linarith

theorem log_factorial_div_bounds {n k : ℕ} (hk : 1≤k) (hkn : k≤n) :
    factorialMain ((n:ℝ)/k)+1-Real.log ((n:ℝ)/k)≤Real.log ((n/k).factorial:ℝ) ∧
    Real.log ((n/k).factorial:ℝ)≤factorialMain ((n:ℝ)/k)+1+Real.log ((n:ℝ)/k) := by
  have hk0 : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hx : (1:ℝ)≤(n:ℝ)/k := (le_div_iff₀ hk0).mpr (by simpa using (show (k:ℝ)≤n by exact_mod_cast hkn))
  have h := log_factorial_floor_bounds hx
  simpa only [Nat.floor_div_natCast,Nat.floor_natCast] using h

end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalLean.NatInterval
/-
# Unsigned Fixed-Point Interval Arithmetic (`S = 10^18`)

Pure Lean 4 Core (`Init` only; zero external dependencies, zero floats).
Every `NIV` value `⟨lo, hi⟩` represents the non-negative real interval
`[lo / S, hi / S]` at scale `S = 10^18`, using arbitrary-precision natural numbers.

Checked operations return `Option NIV`. Mathematical soundness of the basic
operations and checked square root is proved in `JacobsthalFormal.IntervalSoundness`.
Logarithm, exponential, and real-power enclosure soundness remain unproved.
Runtime guards check:
- `lo <= hi`,
- subtraction never underflows `Nat` (`b.hi <= a.lo`),
- division never divides by zero (`b.lo > 0`),
- `sqrt` witnesses satisfy `sLo^2 <= lo * S` and `hi * S <= sHi^2`,
- Taylor (`expPos`) and `artanh` (`lnGe1`) stay inside their numerically checked
  convergence domains with explicit outward-rounded remainder pads.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 3200000

namespace JacobsthalLean

/-- Fixed-point scale `S = 10^18`. -/
def ivScale : Nat := 1000000000000000000

/-- Closed non-negative interval `[lo / ivScale, hi / ivScale]`. -/
structure NIV where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq, Inhabited

namespace NIV

def mkChecked (lo hi : Nat) : Option NIV :=
  if lo <= hi then some ⟨lo, hi⟩ else none

def ofNat (n : Nat) : NIV :=
  ⟨ivScale * n, ivScale * n⟩

/-- The Lean 4.19 multiplication-order workaround preserves the original evaluator. -/
theorem ofNat_eq_original (n : Nat) :
    ofNat n = (⟨n * ivScale, n * ivScale⟩ : NIV) :=
  congrArg (fun t => (⟨t, t⟩ : NIV)) (Nat.mul_comm ivScale n)


def frac (num den : Nat) : Option NIV :=
  if den == 0 then none
  else mkChecked ((ivScale * num) / den) ((ivScale * num + den - 1) / den)

def add (a b : NIV) : NIV :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

def subChecked (a b : NIV) : Option NIV :=
  if b.hi <= a.lo then
    mkChecked (a.lo - b.hi) (a.hi - b.lo)
  else
    none

def mul (a b : NIV) : NIV :=
  ⟨(a.lo * b.lo) / ivScale, (ivScale + a.hi * b.hi - 1) / ivScale⟩

def divChecked (a b : NIV) : Option NIV :=
  if b.lo == 0 then none
  else mkChecked ((ivScale * a.lo) / b.hi) ((ivScale * a.hi + b.lo - 1) / b.lo)

def minIv (a b : NIV) : NIV :=
  ⟨if a.lo <= b.lo then a.lo else b.lo,
   if a.hi <= b.hi then a.hi else b.hi⟩

private def bitLengthAux (n fuel acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    if n == 0 then acc
    else bitLengthAux (n / 2) fuel' (acc + 1)

private def newtonSqrtAux (n x steps : Nat) : Nat :=
  match steps with
  | 0 => x
  | steps' + 1 =>
    if x == 0 then 0
    else
      let nx := (x + n / x) / 2
      if x <= nx then x else newtonSqrtAux n nx steps'

/-- Candidate integer floor square root using a 512-bit candidate-size budget.
    Correctness of accepted outputs is enforced by `sqrtChecked` witnesses. -/
def isqrtFloorCand (n : Nat) : Nat :=
  if n == 0 then 0
  else
    let bits := bitLengthAux n 512 0
    let x0 := Nat.shiftLeft 1 ((bits + 1) / 2)
    newtonSqrtAux n x0 (bits + 1)

/-- Outward-rounded square root with explicit runtime witness verification:
    `sLo * sLo <= a.lo * S` and `a.hi * S <= sHi * sHi`. -/
def sqrtChecked (a : NIV) : Option NIV :=
  let targetLo := ivScale * a.lo
  let targetHi := ivScale * a.hi
  let sLo := isqrtFloorCand targetLo
  let sHi0 := isqrtFloorCand targetHi
  let sHi := if sHi0 * sHi0 < targetHi then sHi0 + 1 else sHi0
  if (sLo * sLo <= targetLo) && (targetHi <= sHi * sHi) && (sLo <= sHi) then
    some ⟨sLo, sHi⟩
  else
    none

def expTaylorLoop (u : NIV) (k fuel : Nat) (term tot : NIV) : Option NIV :=
  match fuel with
  | 0 => some tot
  | fuel' + 1 =>
    match divChecked (mul term u) (ofNat k) with
    | none => none
    | some nextTerm => expTaylorLoop u (k + 1) fuel' nextTerm (add tot nextTerm)

def squareN (v : NIV) (steps : Nat) : NIV :=
  match steps with
  | 0 => v
  | steps' + 1 => squareN (mul v v) steps'

/-- Outward-rounded `exp(x)` for `x = xScaled / ivScale >= 0` (`x / 2048 < 0.05`).
    For `0 <= u < 1/20`, the 16-term Taylor tail `sum_{k>=17} u^k / k!` is
    non-negative and `< (1/20)^17 / 17! * (20/19) < 3e-37 << 10^-18`, so
    `[tot.lo, tot.hi + 2]` strictly encloses `exp(u)` prior to 11 squarings. -/
def expPosScalar (xScaled : Nat) : Option NIV :=
  let uLo := xScaled / 2048
  let uHi := (xScaled + 2047) / 2048
  if !(uHi < ivScale / 20) then none
  else
    let u : NIV := ⟨uLo, uHi⟩
    match expTaylorLoop u 1 16 (ofNat 1) (ofNat 1) with
    | none => none
    | some tot =>
      let padded : NIV := ⟨tot.lo, tot.hi + 2⟩
      some (squareN padded 11)

def expPos (a : NIV) : Option NIV :=
  match expPosScalar a.lo, expPosScalar a.hi with
  | some eLo, some eHi => mkChecked eLo.lo eHi.hi
  | _, _ => none

def expNeg (a : NIV) : Option NIV :=
  match expPos a with
  | none => none
  | some ep => divChecked (ofNat 1) ep

def sqrtIterN (cur : NIV) (steps : Nat) : Option NIV :=
  match steps with
  | 0 => some cur
  | steps' + 1 =>
    match sqrtChecked cur with
    | none => none
    | some nxt => sqrtIterN nxt steps'

-- Keep the interval operations abstract while proving the recursion equations.
private def artanhLoopWith (mul : NIV → NIV → NIV) (divide : NIV → NIV → Option NIV)
    (natIv : Nat → NIV) (add : NIV → NIV → NIV) (w2 : NIV) :
    Nat → Nat → NIV → NIV → Option NIV
  | 0, _, _, ser => some ser
  | fuel + 1, k, pwr, ser =>
    let nextPwr := mul pwr w2
    (divide nextPwr (natIv (2 * k + 1))).bind fun term =>
      artanhLoopWith mul divide natIv add w2 fuel (k + 1) nextPwr (add ser term)

def artanhLoop (w2 : NIV) (k fuel : Nat) (pwr ser : NIV) : Option NIV :=
  artanhLoopWith mul divChecked ofNat add w2 fuel k pwr ser

private theorem artanhLoopWith_succ (mul : NIV → NIV → NIV) (divide : NIV → NIV → Option NIV)
    (natIv : Nat → NIV) (add : NIV → NIV → NIV) (w2 : NIV) (k fuel : Nat) (pwr ser : NIV) :
    artanhLoopWith mul divide natIv add w2 (fuel + 1) k pwr ser =
      (divide (mul pwr w2) (natIv (2 * k + 1))).bind (fun term =>
        artanhLoopWith mul divide natIv add w2 fuel (k + 1) (mul pwr w2) (add ser term)) := rfl

theorem artanhLoop_zero (w2 pwr ser : NIV) (k : Nat) : artanhLoop w2 k 0 pwr ser = some ser := rfl

theorem artanhLoop_succ (w2 pwr ser : NIV) (k fuel : Nat) :
    artanhLoop w2 k (fuel + 1) pwr ser =
      (divChecked (mul pwr w2) (ofNat (2 * k + 1))).bind (fun term =>
        artanhLoop w2 (k + 1) fuel (mul pwr w2) (add ser term)) :=
  artanhLoopWith_succ mul divChecked ofNat add w2 k fuel pwr ser

def lnGe1Scalar (yScaled : Nat) : Option NIV :=
  if yScaled < ivScale then none
  else if yScaled == ivScale then some ⟨0, 0⟩
  else
    match sqrtIterN ⟨yScaled, yScaled⟩ 11 with
    | none => none
    | some cur =>
      match subChecked cur (ofNat 1) with
      | none => none
      | some num =>
        match divChecked num (add cur (ofNat 1)) with
        | none => none
        | some w =>
          if !(w.hi < ivScale / 50) then none
          else
            let w2 := mul w w
            match artanhLoop w2 1 9 w w with
            | none => none
            | some ser =>
              let twoSer : NIV := ⟨2 * ser.lo, 2 * ser.hi + 2⟩
              some (mul (ofNat 2048) twoSer)

def lnGe1 (a : NIV) : Option NIV :=
  if a.lo < ivScale then none
  else
    match lnGe1Scalar a.lo, lnGe1Scalar a.hi with
    | some lLo, some lHi => mkChecked lLo.lo lHi.hi
    | _, _ => none

def powGe1 (base exp : NIV) : Option NIV :=
  match lnGe1 base with
  | none => none
  | some lb => expPos (mul exp lb)

/-- Self-test: `1 in ln(exp(1))` with enclosure width `< 10^-12`. -/
def checkIntervalSelfTest : Bool :=
  match expPos (ofNat 1) with
  | none => false
  | some e1 =>
    match lnGe1 e1 with
    | none => false
    | some lne1 =>
      (lne1.lo <= ivScale) && (ivScale <= lne1.hi) &&
      (lne1.hi - lne1.lo < 1000000)

/-- Regression coverage for the largest V2.6 schedule cutoff. This is a finite
    arithmetic check, not a proof of logarithm/exponential enclosure soundness. -/
def checkV26Range : Bool :=
  match lnGe1 (ofNat (10^20)), frac 41 20 with
  | some lg, some e =>
    match powGe1 (ofNat (10^20)) e with
    | some power => (46 * ivScale ≤ lg.lo) && (lg.hi ≤ 47 * ivScale) &&
      (10^40 * ivScale ≤ power.lo) && (power.hi ≤ 10^42 * ivScale)
    | none => false
  | _, _ => false

/-- Pointwise preservation of the original Lean 4.15 evaluator. -/
theorem frac_eq_original (num den : Nat) :
    frac num den = (
  if den == 0 then none
  else mkChecked ((num * ivScale) / den) ((num * ivScale + den - 1) / den)
    ) := by
  simp only [frac, Nat.mul_comm, Nat.add_comm]


/-- Pointwise preservation of the original Lean 4.15 evaluator. -/
theorem mul_eq_original (a b : NIV) :
    mul a b = (
  ⟨(a.lo * b.lo) / ivScale, (a.hi * b.hi + ivScale - 1) / ivScale⟩
    ) := by
  simp only [mul, Nat.mul_comm, Nat.add_comm]


/-- Pointwise preservation of the original Lean 4.15 evaluator. -/
theorem divChecked_eq_original (a b : NIV) :
    divChecked a b = (
  if b.lo == 0 then none
  else mkChecked ((a.lo * ivScale) / b.hi) ((a.hi * ivScale + b.lo - 1) / b.lo)
    ) := by
  simp only [divChecked, Nat.mul_comm, Nat.add_comm]


/-- Pointwise preservation of the original Lean 4.15 evaluator. -/
theorem sqrtChecked_eq_original (a : NIV) :
    sqrtChecked a = (
  let targetLo := a.lo * ivScale
  let targetHi := a.hi * ivScale
  let sLo := isqrtFloorCand targetLo
  let sHi0 := isqrtFloorCand targetHi
  let sHi := if sHi0 * sHi0 < targetHi then sHi0 + 1 else sHi0
  if (sLo * sLo <= targetLo) && (targetHi <= sHi * sHi) && (sLo <= sHi) then
    some ⟨sLo, sHi⟩
  else
    none
    ) := by
  simp only [sqrtChecked, Nat.mul_comm, Nat.add_comm]

end NIV

theorem interval_self_test_passed : NIV.checkIntervalSelfTest = true := by decide +kernel

theorem interval_v26_range_test_passed : NIV.checkV26Range = true := by decide +kernel

end JacobsthalLean

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.LogarithmCertificateData
namespace JacobsthalFormal
open JacobsthalLean
structure LogSeriesCertificate where
  arg : NIV
  w : NIV
  trace : List (NIV × NIV)
  value : NIV
  shift : Nat
  deriving Repr, DecidableEq

end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.IntervalSoundness

namespace JacobsthalFormal
open JacobsthalLean
noncomputable section

/-- Mathematical meaning of the existing executable fixed-point intervals. -/
def Encloses (a : NIV) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ x * (ivScale : ℝ) ∧ x * (ivScale : ℝ) ≤ (a.hi : ℝ)

theorem scale_pos : (0 : ℝ) < ivScale := by norm_num [ivScale]

theorem Encloses.nonneg {a : NIV} {x : ℝ} (h : Encloses a x) : 0 ≤ x := by
  have hl : (0 : ℝ) ≤ a.lo := Nat.cast_nonneg _
  have hp := scale_pos
  dsimp [Encloses] at h
  nlinarith

theorem Encloses.ordered {a : NIV} {x : ℝ} (h : Encloses a x) : a.lo ≤ a.hi := by
  have hh := h.1.trans h.2
  exact_mod_cast hh

theorem mkChecked_values {lo hi : ℕ} {c : NIV} (h : NIV.mkChecked lo hi = some c) :
    c.lo = lo ∧ c.hi = hi := by
  unfold NIV.mkChecked at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · contradiction

theorem floor_ceil_scaled (n d : ℕ) (hd : 0 < d) :
    ((n / d : ℕ) : ℝ) * d ≤ n ∧
      (n : ℝ) ≤ (((n + d - 1) / d : ℕ) : ℝ) * d := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self n d
  · have hr := Nat.mod_lt (n + d - 1) hd
    have he : (n + d - 1) / d * d + (n + d - 1) % d = n + d - 1 := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod (n + d - 1) d
    have hh : n ≤ (n + d - 1) / d * d := by omega
    exact_mod_cast hh

theorem encloses_ofNat (n : ℕ) : Encloses (NIV.ofNat n) n := by
  simp [Encloses, NIV.ofNat, mul_comm]

theorem encloses_add {a b : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (NIV.add a b) (x + y) := by
  dsimp [Encloses, NIV.add] at *
  push_cast
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

theorem encloses_mul {a b : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (NIV.mul a b) (x * y) := by
  rw [NIV.mul_eq_original]
  have hp := scale_pos
  have hn : 0 < ivScale := by decide
  have hlo := (floor_ceil_scaled (a.lo * b.lo) ivScale hn).1
  have hhi := (floor_ceil_scaled (a.hi * b.hi) ivScale hn).2
  have hxylo := mul_le_mul ha.1 hb.1 (Nat.cast_nonneg b.lo)
    (mul_nonneg ha.nonneg hp.le)
  have hxyhi := mul_le_mul ha.2 hb.2 (mul_nonneg hb.nonneg hp.le) (Nat.cast_nonneg a.hi)
  push_cast at hlo hhi
  constructor
  · change (((a.lo * b.lo) / ivScale : ℕ) : ℝ) ≤ (x * y) * ivScale
    nlinarith
  · change (x * y) * ivScale ≤ (((a.hi * b.hi + ivScale - 1) / ivScale : ℕ) : ℝ)
    nlinarith

theorem encloses_sub {a b c : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y)
    (hc : NIV.subChecked a b = some c) : Encloses c (x - y) := by
  unfold NIV.subChecked at hc
  split at hc
  next hguard =>
    obtain ⟨hlo, hhi⟩ := mkChecked_values hc
    have hguard2 : b.lo ≤ a.hi := le_trans hb.ordered (le_trans hguard ha.ordered)
    constructor
    · rw [hlo, Nat.cast_sub hguard]
      nlinarith [ha.1, hb.2]
    · rw [hhi, Nat.cast_sub hguard2]
      nlinarith [ha.2, hb.1]
  next => contradiction

theorem encloses_div {a b c : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y)
    (hc : NIV.divChecked a b = some c) : Encloses c (x / y) := by
  rw [NIV.divChecked_eq_original] at hc
  split at hc
  next => contradiction
  next hguard =>
    have hb0 : 0 < b.lo := Nat.pos_of_ne_zero (by simpa using hguard)
    have hbh : 0 < b.hi := lt_of_lt_of_le hb0 hb.ordered
    have hy : 0 < y := by
      have hlo : (0 : ℝ) < b.lo := by exact_mod_cast hb0
      have hp := scale_pos
      nlinarith [hb.1]
    obtain ⟨hcl, hch⟩ := mkChecked_values hc
    have hlo := (floor_ceil_scaled (a.lo * ivScale) b.hi hbh).1
    have hhi := (floor_ceil_scaled (a.hi * ivScale) b.lo hb0).2
    have hmullo := mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg c.lo)
    have hmulhi := mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg c.hi)
    push_cast at hlo hhi
    rw [← hcl] at hlo
    rw [← hch] at hhi
    have hp := scale_pos
    have hxl : (c.lo : ℝ) * y ≤ x * ivScale := by nlinarith [ha.1]
    have hxh : x * ivScale ≤ (c.hi : ℝ) * y := by nlinarith [ha.2]
    constructor
    · change (c.lo : ℝ) ≤ x / y * ivScale
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hy).mpr hxl
    · change x / y * ivScale ≤ (c.hi : ℝ)
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hy).mpr hxh

theorem encloses_frac {n d : ℕ} {c : NIV} (hc : NIV.frac n d = some c) :
    Encloses c ((n : ℝ) / d) := by
  rw [NIV.frac_eq_original] at hc
  split at hc
  next => contradiction
  next hd =>
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by simpa using hd)
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    obtain ⟨hlo, hhi⟩ := mkChecked_values hc
    have hb := floor_ceil_scaled (n * ivScale) d hd0
    push_cast at hb
    constructor
    · change (c.lo : ℝ) ≤ (n : ℝ) / d * ivScale
      rw [hlo, div_mul_eq_mul_div]
      exact (le_div_iff₀ hdR).mpr hb.1
    · change (n : ℝ) / d * ivScale ≤ (c.hi : ℝ)
      rw [hhi, div_mul_eq_mul_div]
      exact (div_le_iff₀ hdR).mpr hb.2

/-- Square-root soundness relies on checked integer witnesses, not on trusting Newton iteration. -/
theorem encloses_sqrt_witness {a : NIV} {x : ℝ} (ha : Encloses a x) (lo hi : ℕ)
    (hl : lo * lo ≤ a.lo * ivScale) (hh : a.hi * ivScale ≤ hi * hi) :
    Encloses ⟨lo, hi⟩ (Real.sqrt x) := by
  have hp := scale_pos
  have hs := Real.sq_sqrt ha.nonneg
  have hsn := Real.sqrt_nonneg x
  have hlR : (lo : ℝ) * lo ≤ (a.lo : ℝ) * ivScale := by exact_mod_cast hl
  have hhR : (a.hi : ℝ) * ivScale ≤ (hi : ℝ) * hi := by exact_mod_cast hh
  have hal := mul_le_mul_of_nonneg_right ha.1 hp.le
  have hah := mul_le_mul_of_nonneg_right ha.2 hp.le
  have he : (Real.sqrt x * (ivScale : ℝ))^2 = x * ivScale * ivScale := by
    rw [mul_pow, hs]
    ring
  have hn : 0 ≤ Real.sqrt x * (ivScale : ℝ) := mul_nonneg hsn hp.le
  have hlo0 : (0 : ℝ) ≤ lo := Nat.cast_nonneg _
  have hhi0 : (0 : ℝ) ≤ hi := Nat.cast_nonneg _
  have hlsq : (lo : ℝ)^2 ≤ (Real.sqrt x * (ivScale : ℝ))^2 := by
    rw [he, pow_two]
    exact hlR.trans hal
  have hhsq : (Real.sqrt x * (ivScale : ℝ))^2 ≤ (hi : ℝ)^2 := by
    rw [he, pow_two]
    exact hah.trans hhR
  exact ⟨(sq_le_sq₀ hlo0 hn).mp hlsq, (sq_le_sq₀ hn hhi0).mp hhsq⟩

theorem encloses_sqrt {a c : NIV} {x : ℝ} (ha : Encloses a x)
    (hc : NIV.sqrtChecked a = some c) : Encloses c (Real.sqrt x) := by
  rw [NIV.sqrtChecked_eq_original] at hc
  let lo := NIV.isqrtFloorCand (a.lo * ivScale)
  let hi0 := NIV.isqrtFloorCand (a.hi * ivScale)
  let hi := if hi0 * hi0 < a.hi * ivScale then hi0 + 1 else hi0
  change (if (decide (lo * lo ≤ a.lo * ivScale) &&
    decide (a.hi * ivScale ≤ hi * hi) && decide (lo ≤ hi)) then some ⟨lo, hi⟩ else none) = some c at hc
  by_cases hg : (lo * lo ≤ a.lo * ivScale ∧ a.hi * ivScale ≤ hi * hi) ∧ lo ≤ hi
  · have hb : (decide (lo * lo ≤ a.lo * ivScale) &&
        decide (a.hi * ivScale ≤ hi * hi) && decide (lo ≤ hi)) = true := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hg
    rw [if_pos hb] at hc
    cases hc
    exact encloses_sqrt_witness ha lo hi hg.1.1 hg.1.2
  · have hb : ¬(decide (lo * lo ≤ a.lo * ivScale) &&
        decide (a.hi * ivScale ≤ hi * hi) && decide (lo ≤ hi)) = true := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hg
    rw [if_neg hb] at hc
    contradiction

end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.ExponentialRemainder

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators

noncomputable def expPolynomial16 (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 17, u ^ k / (Nat.factorial k : ℝ)

/-- The exact real Taylor remainder needed by the unsigned interval exponential.
    The error is at most one unit at the implementation's 10^18 scale. -/
theorem expPolynomial16_bounds {u : ℝ} (hu : 0 ≤ u) (hu20 : u ≤ 1 / 20) :
    expPolynomial16 u ≤ Real.exp u ∧
      Real.exp u ≤ expPolynomial16 u + 1 / (ivScale : ℝ) := by
  refine ⟨Real.sum_le_exp_of_nonneg hu 17, ?_⟩
  have he := Real.exp_bound' hu (show u ≤ 1 by linarith) (show 0 < 17 by decide)
  have hr : u ^ 17 * (17 + 1 : ℝ) / ((Nat.factorial 17 : ℝ) * 17) ≤
      1 / (ivScale : ℝ) := by
    calc
      u ^ 17 * (17 + 1 : ℝ) / ((Nat.factorial 17 : ℝ) * 17) ≤
          (1 / 20 : ℝ) ^ 17 * (17 + 1) / ((Nat.factorial 17 : ℝ) * 17) := by
        gcongr
      _ ≤ 1 / (ivScale : ℝ) := by norm_num [ivScale, Nat.factorial]
  exact he.trans (add_le_add le_rfl hr)

/-- The actual two-unit upper padding is sufficient once the Taylor-loop
    enclosure is established. No floating-point estimate is used. -/
theorem encloses_exp_padding {u : ℝ} {tot : NIV} (hu : 0 ≤ u) (hu20 : u ≤ 1 / 20)
    (ht : Encloses tot (expPolynomial16 u)) :
    Encloses ⟨tot.lo, tot.hi + 2⟩ (Real.exp u) := by
  have he := expPolynomial16_bounds hu hu20
  have hp := scale_pos
  have hd : (1 / (ivScale : ℝ)) * ivScale = 1 := div_mul_cancel₀ 1 hp.ne'
  dsimp [Encloses] at ht ⊢
  push_cast
  constructor <;> nlinarith [he.1, he.2, ht.1, ht.2]

theorem encloses_min {a b : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (NIV.minIv a b) (min x y) := by
  have hp := scale_pos
  have hlo : (min a.lo b.lo : ℕ) ≤ a.lo := Nat.min_le_left _ _
  have hlo' : (min a.lo b.lo : ℕ) ≤ b.lo := Nat.min_le_right _ _
  have h1 : ((min a.lo b.lo : ℕ) : ℝ) ≤ x * ivScale :=
    (show ((min a.lo b.lo : ℕ) : ℝ) ≤ (a.lo : ℝ) by exact_mod_cast hlo).trans ha.1
  have h2 : ((min a.lo b.lo : ℕ) : ℝ) ≤ y * ivScale :=
    (show ((min a.lo b.lo : ℕ) : ℝ) ≤ (b.lo : ℝ) by exact_mod_cast hlo').trans hb.1
  have h3 : min x y * ivScale ≤ (a.hi : ℝ) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans ha.2
  have h4 : min x y * ivScale ≤ (b.hi : ℝ) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le).trans hb.2
  have h5 : ((min a.lo b.lo : ℕ) : ℝ) ≤ min x y * ivScale := by
    rw [min_mul_of_nonneg _ _ hp.le]
    exact le_min h1 h2
  have h6 : min x y * ivScale ≤ ((min a.hi b.hi : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min h3 h4
  simpa only [Encloses, NIV.minIv, Nat.min_def] using And.intro h5 h6

end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.ExponentialSoundness

set_option maxRecDepth 200000

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators
noncomputable section

def expTerm (u : ℝ) (k : ℕ) : ℝ := u ^ k / (Nat.factorial k : ℝ)
def expSum (u : ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, expTerm u i

theorem expTerm_succ (u : ℝ) (k : ℕ) :
    expTerm u (k+1) = expTerm u k * u / (k+1 : ℕ) := by
  unfold expTerm
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  have hf : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hf, hk] <;> ring_nf <;> simp

theorem expSum_succ (u : ℝ) (k : ℕ) : expSum u (k+1) = expSum u k + expTerm u k :=
  Finset.sum_range_succ _ _

theorem encloses_expTaylorLoop {u : NIV} {x : ℝ} (hu : Encloses u x)
    (fuel : ℕ) {k : ℕ} {term tot c : NIV}
    (ht : Encloses term (expTerm x k)) (hs : Encloses tot (expSum x (k+1)))
    (hc : NIV.expTaylorLoop u (k+1) fuel term tot = some c) :
    Encloses c (expSum x (k+fuel+1)) := by
  induction fuel generalizing k term tot c with
  | zero =>
    have htc : tot = c := Option.some.inj
      ((NIV.expTaylorLoop.eq_1 u (k+1) term tot).symm.trans hc)
    subst c
    simpa only [Nat.add_zero] using hs
  | succ fuel ih =>
    have hstep := (NIV.expTaylorLoop.eq_2 u (k+1) term tot fuel).symm.trans hc
    cases hn : NIV.divChecked (NIV.mul term u) (NIV.ofNat (k+1)) with
    | none => simp only [hn, reduceCtorEq] at hstep
    | some next =>
      have hnext : Encloses next (expTerm x (k+1)) := by
        rw [expTerm_succ]
        exact encloses_div (encloses_mul ht hu) (encloses_ofNat _) hn
      have hsum : Encloses (NIV.add tot next) (expSum x (k+1+1)) := by
        rw [expSum_succ]
        exact encloses_add hs hnext
      have hcnext : NIV.expTaylorLoop u (k+1+1) fuel next (NIV.add tot next) = some c := by
        simpa only [hn] using hstep
      have h := ih hnext hsum hcnext
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem encloses_squareN {v : NIV} {x : ℝ} (hv : Encloses v x) (n : ℕ) :
    Encloses (NIV.squareN v n) (x ^ (2 ^ n)) := by
  induction n generalizing v x with
  | zero => simpa [NIV.squareN] using hv
  | succ n ih =>
    have h := ih (encloses_mul hv hv)
    have he : (x*x) ^ (2^n) = x ^ (2^(n+1)) := by
      rw [← pow_two, ← pow_mul]
      congr 1
      rw [pow_succ, Nat.mul_comm]
    rw [he] at h
    exact h

theorem encloses_exp_small {u tot : NIV} {x : ℝ} (hu : Encloses u x)
    (hx : x ≤ 1 / 20)
    (hc : NIV.expTaylorLoop u 1 16 (NIV.ofNat 1) (NIV.ofNat 1) = some tot) :
    Encloses (⟨tot.lo, tot.hi + 2⟩ : NIV) (Real.exp x) := by
  apply encloses_exp_padding hu.nonneg hx
  have ht : Encloses (NIV.ofNat 1) (expTerm x 0) := by simpa [expTerm] using encloses_ofNat 1
  have hs : Encloses (NIV.ofNat 1) (expSum x (0+1)) := by
    simpa [expSum, expTerm] using encloses_ofNat 1
  exact encloses_expTaylorLoop hu 16 ht hs hc

theorem encloses_exp_reduction (n : ℕ) :
    Encloses (⟨n / 2048, (n + 2047) / 2048⟩ : NIV)
      ((n : ℝ) / ivScale / 2048) := by
  have hb := floor_ceil_scaled n 2048 (by decide)
  have he : (n : ℝ) / ivScale / 2048 * ivScale = (n : ℝ) / 2048 := by
    field_simp [scale_pos.ne'] <;> ring
  constructor
  · change ((n / 2048 : ℕ) : ℝ) ≤ (n : ℝ) / ivScale / 2048 * ivScale
    rw [he]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2048)).mpr hb.1
  · change (n : ℝ) / ivScale / 2048 * ivScale ≤ (((n + 2047) / 2048 : ℕ) : ℝ)
    rw [he]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2048)).mpr hb.2

theorem encloses_expPosScalar {n : ℕ} {c : NIV}
    (hc : NIV.expPosScalar n = some c) : Encloses c (Real.exp ((n : ℝ) / ivScale)) := by
  unfold NIV.expPosScalar at hc
  dsimp only at hc
  split at hc
  next => contradiction
  next hg =>
    have hg' : (n + 2047) / 2048 < ivScale / 20 := by simpa using hg
    let u : NIV := ⟨n / 2048, (n + 2047) / 2048⟩
    have hu := encloses_exp_reduction n
    have hx : (n : ℝ) / ivScale / 2048 ≤ 1 / 20 := by
      have hh : (((n + 2047) / 2048 : ℕ) : ℝ) < (ivScale : ℝ) / 20 := by
        have he : ((ivScale / 20 : ℕ) : ℝ) = (ivScale : ℝ) / 20 := by norm_num [ivScale]
        rw [← he]
        exact_mod_cast hg'
      have hp := scale_pos
      have hupper := hu.2
      dsimp at hupper
      nlinarith
    cases ht : NIV.expTaylorLoop u 1 16 (NIV.ofNat 1) (NIV.ofNat 1) with
    | none => simp only [show u = ⟨n / 2048, (n + 2047) / 2048⟩ from rfl] at ht; simp [ht] at hc
    | some tot =>
      change (match NIV.expTaylorLoop u 1 16 (NIV.ofNat 1) (NIV.ofNat 1) with
        | none => none
        | some tot => some (NIV.squareN ⟨tot.lo, tot.hi + 2⟩ 11)) = some c at hc
      rw [ht] at hc
      cases hc
      have h := encloses_squareN (encloses_exp_small hu hx ht) 11
      have he : (Real.exp ((n : ℝ) / ivScale / 2048)) ^ (2 ^ 11) =
          Real.exp ((n : ℝ) / ivScale) := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num <;> ring
      rwa [he] at h

theorem encloses_expPos {a c : NIV} {x : ℝ} (ha : Encloses a x)
    (hc : NIV.expPos a = some c) : Encloses c (Real.exp x) := by
  unfold NIV.expPos at hc
  cases hl : NIV.expPosScalar a.lo with
  | none => simp [hl] at hc
  | some lo =>
    cases hh : NIV.expPosScalar a.hi with
    | none => simp [hh] at hc
    | some hi =>
      rw [hl, hh] at hc
      obtain ⟨cl, ch⟩ := mkChecked_values hc
      have hlo := encloses_expPosScalar hl
      have hhi := encloses_expPosScalar hh
      have hxl : (a.lo : ℝ) / ivScale ≤ x := (div_le_iff₀ scale_pos).mpr ha.1
      have hxh : x ≤ (a.hi : ℝ) / ivScale := (le_div_iff₀ scale_pos).mpr ha.2
      constructor
      · change (c.lo : ℝ) ≤ Real.exp x * ivScale
        rw [cl]
        exact hlo.1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxl) scale_pos.le)
      · change Real.exp x * ivScale ≤ (c.hi : ℝ)
        rw [ch]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxh) scale_pos.le).trans hhi.2

theorem encloses_expNeg {a c : NIV} {x : ℝ} (ha : Encloses a x)
    (hc : NIV.expNeg a = some c) : Encloses c (Real.exp (-x)) := by
  unfold NIV.expNeg at hc
  cases he : NIV.expPos a with
  | none => simp [he] at hc
  | some e =>
    rw [he] at hc
    simpa only [Real.exp_neg, one_div, Nat.cast_one] using
      encloses_div (encloses_ofNat 1) (encloses_expPos ha he) hc

end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.LogarithmRemainder

set_option maxHeartbeats 3200000

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators
noncomputable section

def oddLogSum (w : ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, w^(2*i+1)/(2*i+1)

/-- Exact cancellation of the even powers in the two degree-20 log polynomials. -/
theorem log_polynomial_difference (w : ℝ) :
    (∑ i ∈ Finset.range 20, w^(i+1)/(i+1)) -
    (∑ i ∈ Finset.range 20, (-w)^(i+1)/(i+1)) = 2*oddLogSum w 10 := by
  norm_num [oddLogSum, Finset.sum_range_succ]
  ring

/-- The positive odd-power logarithm polynomial has a one-unit fixed-point tail bound. -/
theorem oddLogSum_bounds {w : ℝ} (hw : 0 ≤ w) (hw50 : w ≤ 1/50) :
    2*oddLogSum w 10 ≤ Real.log (1+w)-Real.log (1-w) ∧
    Real.log (1+w)-Real.log (1-w) ≤ 2*oddLogSum w 10 + 1/(ivScale:ℝ) := by
  have hw1 : |w| < 1 := by rw [abs_of_nonneg hw]; linarith
  have hn1 : |-w| < 1 := by simpa using hw1
  have hspos := Real.hasSum_pow_div_log_of_abs_lt_one hw1
  have hsneg := Real.hasSum_pow_div_log_of_abs_lt_one hn1
  have hs : HasSum (fun i : ℕ => w^(i+1)/(i+1) - (-w)^(i+1)/(i+1))
      (Real.log (1+w)-Real.log (1-w)) := by
    convert hspos.sub hsneg using 1 <;> simp <;> ring
  have hnonneg (i : ℕ) : 0 ≤ w^(i+1)/(i+1) - (-w)^(i+1)/(i+1) := by
    have hp : (-w)^(i+1) ≤ w^(i+1) := by
      calc
        (-w)^(i+1) ≤ |(-w)^(i+1)| := le_abs_self _
        _ = w^(i+1) := by simp [abs_of_nonneg hw]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right hp (by positivity))
  have hlo := hs.summable.sum_le_tsum (Finset.range 20) (fun i _ => hnonneg i)
  rw [hs.tsum_eq, Finset.sum_sub_distrib, log_polynomial_difference] at hlo
  refine ⟨hlo, ?_⟩
  have hp := Real.abs_log_sub_add_sum_range_le hw1 20
  have hn := Real.abs_log_sub_add_sum_range_le hn1 20
  simp only [abs_of_nonneg hw, abs_neg, sub_neg_eq_add] at hp hn
  have he := log_polynomial_difference w
  have hr : 2*w^21/(1-w) ≤ 1/(ivScale:ℝ) := by
    calc
      2*w^21/(1-w) ≤ 2*(1/50:ℝ)^21/(1-1/50) := by gcongr
      _ ≤ 1/(ivScale:ℝ) := by norm_num [ivScale]
  have hp' := (abs_le.mp hp).1
  have hn' := (abs_le.mp hn).2
  have hr' : 2*(w^21/(1-w)) ≤ 1/(ivScale:ℝ) := by simpa only [mul_div_assoc] using hr
  norm_num only at hp' hn'
  linarith only [he,hp',hn',hr']

theorem log_from_ratio {y : ℝ} (hy : 1 ≤ y) :
    Real.log (1+(y-1)/(y+1))-Real.log (1-(y-1)/(y+1)) = Real.log y := by
  have hy0 : 0 < y := by linarith
  have hd : y+1 ≠ 0 := by linarith
  have hm : 1-(y-1)/(y+1) ≠ 0 := by
    rw [show 1-(y-1)/(y+1) = 2/(y+1) by field_simp [hd] <;> ring]
    exact div_ne_zero (by norm_num) hd
  have hp : 1+(y-1)/(y+1) ≠ 0 := by
    rw [show 1+(y-1)/(y+1) = (2*y)/(y+1) by field_simp [hd] <;> ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) hy0.ne') hd
  rw [← Real.log_div hp hm]
  congr 1
  field_simp <;> ring

/-- The two-unit upper padding used by the logarithm implementation is adequate. -/
theorem encloses_log_padding {w : ℝ} {ser : NIV} (hw : 0 ≤ w) (hw50 : w ≤ 1/50)
    (hs : Encloses ser (oddLogSum w 10)) :
    Encloses (⟨2*ser.lo, 2*ser.hi+2⟩ : NIV) (Real.log (1+w)-Real.log (1-w)) := by
  have h := oddLogSum_bounds hw hw50
  have hp := scale_pos
  have he : (1/(ivScale:ℝ))*ivScale=1 := div_mul_cancel₀ 1 hp.ne'
  dsimp [Encloses] at hs ⊢
  push_cast
  constructor <;> nlinarith [h.1,h.2,hs.1,hs.2]

end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.LogarithmSoundness

set_option maxHeartbeats 3200000
set_option maxRecDepth 200000

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators
noncomputable section

def sqrtRealN (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => sqrtRealN (Real.sqrt x) n

theorem sqrtRealN_ge_one {x : ℝ} (hx : 1 ≤ x) (n : ℕ) : 1 ≤ sqrtRealN x n := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (Real.one_le_sqrt.mpr hx)

theorem sqrtRealN_log {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    Real.log x = ((2^n : ℕ) : ℝ)*Real.log (sqrtRealN x n) := by
  induction n generalizing x with
  | zero => simp [sqrtRealN]
  | succ n ih =>
    have h := ih (Real.one_le_sqrt.mpr hx)
    rw [Real.log_sqrt (show 0 ≤ x by linarith)] at h
    simp only [sqrtRealN, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    linarith

theorem encloses_sqrtIterN {a c : NIV} {x : ℝ} (ha : Encloses a x) (n : ℕ)
    (hc : NIV.sqrtIterN a n = some c) : Encloses c (sqrtRealN x n) := by
  induction n generalizing a c x with
  | zero =>
    simp only [NIV.sqrtIterN, Option.some.injEq] at hc
    subst c
    exact ha
  | succ n ih =>
    cases hs : NIV.sqrtChecked a with
    | none => simp [NIV.sqrtIterN, hs] at hc
    | some b =>
      simp only [NIV.sqrtIterN, hs] at hc
      exact ih (encloses_sqrt ha hs) hc

theorem oddLogSum_succ (w : ℝ) (k : ℕ) :
    oddLogSum w (k+1) = oddLogSum w k + w^(2*k+1)/(2*k+1) :=
  Finset.sum_range_succ _ _

/- Lean 4.19 eagerly reduces the concrete interval arithmetic while generating
   the recursive equation theorem. Abstract the four interval operations from
   the existing evaluator body, then prove the equations generically. The bridge
   is kernel-checked definitional equality of whole functions; no evaluator or
   theorem statement is changed. addDecl checks the generated safe definition. -/
namespace LogarithmRecurrence419

def abstractScalar (mul : NIV → NIV → NIV)
    (divide : NIV → NIV → Option NIV)
    (natIv : Nat → NIV)
    (add : NIV → NIV → NIV)
    (subtract : NIV → NIV → Option NIV)
    (sqrtIter : NIV → Nat → Option NIV)
    (artanh : NIV → Nat → Nat → NIV → NIV → Option NIV) (yScaled : Nat) : Option NIV :=
  if yScaled < ivScale then none
  else if yScaled == ivScale then some ⟨0, 0⟩
  else
    match sqrtIter ⟨yScaled, yScaled⟩ 11 with
    | none => none
    | some cur =>
      match subtract cur (natIv 1) with
      | none => none
      | some num =>
        match divide num (add cur (natIv 1)) with
        | none => none
        | some w =>
          if !(w.hi < ivScale / 50) then none
          else
            let w2 := mul w w
            match artanh w2 1 9 w w with
            | none => none
            | some ser =>
              let twoSer : NIV := ⟨2 * ser.lo, 2 * ser.hi + 2⟩
              some (mul (natIv 2048) twoSer)


theorem scalar_fun_eq : NIV.lnGe1Scalar = abstractScalar NIV.mul NIV.divChecked NIV.ofNat NIV.add NIV.subChecked NIV.sqrtIterN NIV.artanhLoop := by
  delta NIV.lnGe1Scalar abstractScalar
  rfl

theorem abstractScalar_eq (mul : NIV → NIV → NIV)
    (divide : NIV → NIV → Option NIV)
    (natIv : Nat → NIV)
    (add : NIV → NIV → NIV)
    (subtract : NIV → NIV → Option NIV)
    (sqrtIter : NIV → Nat → Option NIV)
    (artanh : NIV → Nat → Nat → NIV → NIV → Option NIV) (yScaled : Nat) :
    abstractScalar mul divide natIv add subtract sqrtIter artanh yScaled =
  if yScaled < ivScale then none
  else if yScaled == ivScale then some ⟨0, 0⟩
  else
    match sqrtIter ⟨yScaled, yScaled⟩ 11 with
    | none => none
    | some cur =>
      match subtract cur (natIv 1) with
      | none => none
      | some num =>
        match divide num (add cur (natIv 1)) with
        | none => none
        | some w =>
          if !(w.hi < ivScale / 50) then none
          else
            let w2 := mul w w
            match artanh w2 1 9 w w with
            | none => none
            | some ser =>
              let twoSer : NIV := ⟨2 * ser.lo, 2 * ser.hi + 2⟩
              some (mul (natIv 2048) twoSer) := by rfl

end LogarithmRecurrence419

theorem encloses_artanhLoop {w2 pwr ser c : NIV} {w : ℝ} {k : ℕ}
    (hw2 : Encloses w2 (w*w)) (hp : Encloses pwr (w^(2*k+1)))
    (hs : Encloses ser (oddLogSum w (k+1))) (fuel : ℕ)
    (hc : NIV.artanhLoop w2 (k+1) fuel pwr ser = some c) :
    Encloses c (oddLogSum w (k+fuel+1)) := by
  induction fuel generalizing k pwr ser c with
  | zero =>
    have hsc : ser = c := Option.some.inj
      ((NIV.artanhLoop_zero w2 pwr ser (k+1)).symm.trans hc)
    subst c
    simpa only [Nat.add_zero] using hs
  | succ fuel ih =>
    have hstep := (NIV.artanhLoop_succ w2 pwr ser (k+1) fuel).symm.trans hc
    have hpnext : Encloses (NIV.mul pwr w2) (w^(2*(k+1)+1)) := by
      have he : w^(2*k+1)*(w*w) = w^(2*(k+1)+1) := by
        rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
        ring
      rw [← he]
      exact encloses_mul hp hw2
    cases ht : NIV.divChecked (NIV.mul pwr w2) (NIV.ofNat (2*(k+1)+1)) with
    | none => simp only [ht, Option.bind_none, reduceCtorEq] at hstep
    | some term =>
      have hterm := encloses_div hpnext (encloses_ofNat (2*(k+1)+1)) ht
      have hsum : Encloses (NIV.add ser term) (oddLogSum w (k+1+1)) := by
        rw [oddLogSum_succ]
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using encloses_add hs hterm
      have hcnext : NIV.artanhLoop w2 (k+1+1) fuel (NIV.mul pwr w2) (NIV.add ser term) = some c := by
        simpa only [ht, Option.bind_some] using hstep
      have h := ih hpnext hsum hcnext
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem encloses_lnGe1Scalar_abstract419
    (scalarMul : NIV → NIV → NIV)
    (scalarDiv : NIV → NIV → Option NIV)
    (scalarNat : Nat → NIV)
    (scalarAdd : NIV → NIV → NIV)
    (scalarSub : NIV → NIV → Option NIV)
    (scalarSqrt : NIV → Nat → Option NIV)
    (scalarArtanh : NIV → Nat → Nat → NIV → NIV → Option NIV)
    (h_mul : ∀ {a b : NIV} {x y : ℝ}, Encloses a x → Encloses b y → Encloses (scalarMul a b) (x*y))
    (h_div : ∀ {a b c : NIV} {x y : ℝ}, Encloses a x → Encloses b y → scalarDiv a b = some c → Encloses c (x/y))
    (h_nat : ∀ n : Nat, Encloses (scalarNat n) (n : ℝ))
    (h_add : ∀ {a b : NIV} {x y : ℝ}, Encloses a x → Encloses b y → Encloses (scalarAdd a b) (x+y))
    (h_sub : ∀ {a b c : NIV} {x y : ℝ}, Encloses a x → Encloses b y → scalarSub a b = some c → Encloses c (x-y))
    (h_sqrt : ∀ {a c : NIV} {x : ℝ}, Encloses a x → (n : Nat) → scalarSqrt a n = some c → Encloses c (sqrtRealN x n))
    (h_artanh : ∀ {w2 pwr ser c : NIV} {w : ℝ} {k : Nat},
      Encloses w2 (w*w) → Encloses pwr (w^(2*k+1)) → Encloses ser (oddLogSum w (k+1)) →
      (fuel : Nat) → scalarArtanh w2 (k+1) fuel pwr ser = some c → Encloses c (oddLogSum w (k+fuel+1)))
    {n : Nat} {c : NIV}
    (hc : LogarithmRecurrence419.abstractScalar scalarMul scalarDiv scalarNat scalarAdd scalarSub scalarSqrt scalarArtanh n = some c) :
    Encloses c (Real.log ((n : ℝ)/ivScale)) := by
  by_cases hn : n < ivScale
  · simp [LogarithmRecurrence419.abstractScalar_eq, hn] at hc
  have hnS : ivScale ≤ n := by omega
  have hy : (1 : ℝ) ≤ (n:ℝ)/ivScale := by
    apply (le_div_iff₀ scale_pos).mpr
    simpa using (show (ivScale:ℝ) ≤ n by exact_mod_cast hnS)
  by_cases he : n = ivScale
  · subst n
    have hc0 : (⟨0,0⟩ : NIV) = c := by simpa [LogarithmRecurrence419.abstractScalar_eq] using hc
    rw [← hc0]
    simp [Encloses, scale_pos.ne']
  have hbe : (n == ivScale) = false := by simp [he]
  simp only [LogarithmRecurrence419.abstractScalar_eq, if_neg hn, hbe, Bool.false_eq_true, if_false] at hc
  cases hroot : scalarSqrt ⟨n,n⟩ 11 with
  | none => simp [hroot] at hc
  | some cur =>
    rw [hroot] at hc
    dsimp only at hc
    have hpoint : Encloses (⟨n,n⟩ : NIV) ((n:ℝ)/ivScale) := by
      constructor <;> simp [div_mul_cancel₀ _ scale_pos.ne']
    have hcur := h_sqrt hpoint 11 hroot
    let y := sqrtRealN ((n:ℝ)/ivScale) 11
    have hy1 : 1 ≤ y := sqrtRealN_ge_one hy 11
    cases hsub : scalarSub cur (scalarNat 1) with
    | none => simp [hsub] at hc
    | some num =>
      rw [hsub] at hc
      dsimp only at hc
      have hnum : Encloses num (y-1) := h_sub hcur (by simpa using h_nat 1) hsub
      have hden : Encloses (scalarAdd cur (scalarNat 1)) (y+1) := h_add hcur (by simpa using h_nat 1)
      cases hdiv : scalarDiv num (scalarAdd cur (scalarNat 1)) with
      | none => simp [hdiv] at hc
      | some w =>
        rw [hdiv] at hc
        dsimp only at hc
        have hw : Encloses w ((y-1)/(y+1)) := h_div hnum hden hdiv
        split at hc
        next => contradiction
        next hg =>
          have hg' : w.hi < ivScale/50 := by simpa using hg
          have hsmall : (y-1)/(y+1) ≤ 1/50 := by
            have hh : (w.hi:ℝ) < (ivScale:ℝ)/50 := by
              have he : ((ivScale/50:ℕ):ℝ) = (ivScale:ℝ)/50 := by norm_num [ivScale]
              rw [← he]
              exact_mod_cast hg'
            have hp := scale_pos
            nlinarith [hw.2]
          cases hsum : scalarArtanh (scalarMul w w) 1 9 w w with
          | none => simp [hsum] at hc
          | some ser =>
            simp only [hsum, Option.some.injEq] at hc
            subst c
            have hp : Encloses w (((y-1)/(y+1))^(2*0+1)) := by simpa using hw
            have hs : Encloses w (oddLogSum ((y-1)/(y+1)) (0+1)) := by
              simpa [oddLogSum] using hw
            have hpoly := h_artanh (h_mul hw hw) hp hs 9 hsum
            have hlog := encloses_log_padding hw.nonneg hsmall hpoly
            rw [log_from_ratio hy1] at hlog
            have hout := h_mul (h_nat 2048) hlog
            have hscale := sqrtRealN_log hy 11
            norm_num at hscale
            rwa [hscale]

theorem encloses_lnGe1Scalar {n : ℕ} {c : NIV} (hc : NIV.lnGe1Scalar n = some c) :
    Encloses c (Real.log ((n:ℝ)/ivScale)) := by
  apply encloses_lnGe1Scalar_abstract419 NIV.mul NIV.divChecked NIV.ofNat NIV.add NIV.subChecked NIV.sqrtIterN NIV.artanhLoop
    (fun ha hb => encloses_mul ha hb) (fun ha hb h => encloses_div ha hb h)
    encloses_ofNat (fun ha hb => encloses_add ha hb) (fun ha hb h => encloses_sub ha hb h)
    (fun ha n h => encloses_sqrtIterN ha n h)
    (fun hw hp hs fuel h => encloses_artanhLoop hw hp hs fuel h)
  exact (congrFun LogarithmRecurrence419.scalar_fun_eq n).symm.trans hc

theorem encloses_lnGe1 {a c : NIV} {x : ℝ} (ha : Encloses a x)
    (hc : NIV.lnGe1 a = some c) : Encloses c (Real.log x) := by
  unfold NIV.lnGe1 at hc
  split at hc
  next => contradiction
  next hg =>
    have hn : ivScale ≤ a.lo := by omega
    cases hl : NIV.lnGe1Scalar a.lo with
    | none => simp [hl] at hc
    | some lo =>
      cases hh : NIV.lnGe1Scalar a.hi with
      | none => simp [hh] at hc
      | some hi =>
        rw [hl,hh] at hc
        obtain ⟨cl,ch⟩ := mkChecked_values hc
        have hlo := encloses_lnGe1Scalar hl
        have hhi := encloses_lnGe1Scalar hh
        have hxl : (a.lo:ℝ)/ivScale ≤ x := (div_le_iff₀ scale_pos).mpr ha.1
        have hxh : x ≤ (a.hi:ℝ)/ivScale := (le_div_iff₀ scale_pos).mpr ha.2
        have hl1 : (1:ℝ) ≤ (a.lo:ℝ)/ivScale := by
          apply (le_div_iff₀ scale_pos).mpr
          simpa using (show (ivScale:ℝ) ≤ a.lo by exact_mod_cast hn)
        constructor
        · change (c.lo:ℝ) ≤ Real.log x * ivScale
          rw [cl]
          exact hlo.1.trans (mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) hxl) scale_pos.le)
        · change Real.log x * ivScale ≤ (c.hi:ℝ)
          rw [ch]
          exact (mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) hxh) scale_pos.le).trans hhi.2

theorem encloses_powGe1 {a b c : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y)
    (hc : NIV.powGe1 a b = some c) : Encloses c (x^y) := by
  unfold NIV.powGe1 at hc
  cases hl : NIV.lnGe1 a with
  | none => simp [hl] at hc
  | some l =>
    rw [hl] at hc
    have h := encloses_expPos (encloses_mul hb (encloses_lnGe1 ha hl)) hc
    have hx : 0 < x := by
      unfold NIV.lnGe1 at hl
      split at hl
      next => contradiction
      next hg =>
        have hs : (ivScale:ℝ) ≤ a.lo := by exact_mod_cast (show ivScale ≤ a.lo by omega)
        have hp := scale_pos
        nlinarith [ha.1]
    simpa [Real.rpow_def_of_pos hx, mul_comm] using h

end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.FastLogarithm

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators
noncomputable section
theorem oddLogSum_bounds_third {w : ℝ} (hw : 0 ≤ w) (hw3 : w ≤ 1/3) :
    2*oddLogSum w 10 ≤ Real.log (1+w)-Real.log (1-w) ∧
    Real.log (1+w)-Real.log (1-w) ≤ 2*oddLogSum w 10 + 1/(1000000000:ℝ) := by
  have hw1 : |w| < 1 := by rw [abs_of_nonneg hw]; linarith
  have hn1 : |-w| < 1 := by simpa using hw1
  have hspos := Real.hasSum_pow_div_log_of_abs_lt_one hw1
  have hsneg := Real.hasSum_pow_div_log_of_abs_lt_one hn1
  have hs : HasSum (fun i : ℕ => w^(i+1)/(i+1) - (-w)^(i+1)/(i+1))
      (Real.log (1+w)-Real.log (1-w)) := by
    convert hspos.sub hsneg using 1 <;> simp <;> ring
  have hnonneg (i : ℕ) : 0 ≤ w^(i+1)/(i+1) - (-w)^(i+1)/(i+1) := by
    have hp : (-w)^(i+1) ≤ w^(i+1) := by
      calc
        (-w)^(i+1) ≤ |(-w)^(i+1)| := le_abs_self _
        _ = w^(i+1) := by simp [abs_of_nonneg hw]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right hp (by positivity))
  have hlo := hs.summable.sum_le_tsum (Finset.range 20) (fun i _ => hnonneg i)
  rw [hs.tsum_eq, Finset.sum_sub_distrib, log_polynomial_difference] at hlo
  refine ⟨hlo, ?_⟩
  have hp := Real.abs_log_sub_add_sum_range_le hw1 20
  have hn := Real.abs_log_sub_add_sum_range_le hn1 20
  simp only [abs_of_nonneg hw, abs_neg, sub_neg_eq_add] at hp hn
  have he := log_polynomial_difference w
  have hr : 2*w^21/(1-w) ≤ 1/(1000000000:ℝ) := by
    calc
      2*w^21/(1-w) ≤ 2*(1/3:ℝ)^21/(1-1/3) := by gcongr
      _ ≤ 1/(1000000000:ℝ) := by norm_num 
  have hp' := (abs_le.mp hp).1
  have hn' := (abs_le.mp hn).2
  have hr' : 2*(w^21/(1-w)) ≤ 1/(1000000000:ℝ) := by simpa only [mul_div_assoc] using hr
  norm_num only at hp' hn'
  linarith only [he,hp',hn',hr']

end

def logOneTwo (a : NIV) : Option NIV := do
  if a.lo < ivScale ∨ 2*ivScale < a.hi then none else do
  let num ← NIV.subChecked a (NIV.ofNat 1)
  let w ← NIV.divChecked num (NIV.add a (NIV.ofNat 1))
  let ser ← NIV.artanhLoop (NIV.mul w w) 1 9 w w
  pure ⟨2*ser.lo,2*ser.hi+1000000000⟩

noncomputable section

theorem encloses_logOneTwo {a out : NIV} {y : ℝ} (ha : Encloses a y)
    (he : logOneTwo a=some out) : Encloses out (Real.log y) := by
  unfold logOneTwo at he
  split at he
  next h => contradiction
  next h =>
    have hlo : ivScale≤a.lo := by omega
    have hhi : a.hi≤2*ivScale := by omega
    have hy : 1≤y ∧ y≤2 := by
      have hl : (ivScale:ℝ)≤a.lo := by exact_mod_cast hlo
      have hh : (a.hi:ℝ)≤2*ivScale := by exact_mod_cast hhi
      have hS := scale_pos
      constructor <;> nlinarith [ha.1,ha.2]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at he
    obtain ⟨num,hn,w,hw,ser,hs,ho⟩ := he
    cases Option.some.inj ho
    have hn' := encloses_sub ha (show Encloses (NIV.ofNat 1) (1:ℝ) by simpa using encloses_ofNat 1) hn
    have hd' := encloses_add ha (show Encloses (NIV.ofNat 1) (1:ℝ) by simpa using encloses_ofNat 1)
    have hw' := encloses_div hn' hd' hw
    have hp : Encloses w (((y-1)/(y+1))^(2*0+1)) := by simpa using hw'
    have hz : Encloses w (oddLogSum ((y-1)/(y+1)) (0+1)) := by simpa [oddLogSum] using hw'
    have hser := encloses_artanhLoop (encloses_mul hw' hw') hp hz 9 hs
    have hw3 : (y-1)/(y+1)≤1/3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hb := oddLogSum_bounds_third hw'.nonneg hw3
    rw [log_from_ratio hy.1] at hb
    have hS := scale_pos
    have hpad : (1/(1000000000:ℝ))*(ivScale:ℝ)=1000000000 := by norm_num [ivScale]
    dsimp [Encloses] at hser ⊢
    push_cast
    constructor <;> nlinarith [hser.1,hser.2,hb.1,hb.2]


end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.LogarithmCertificate
namespace JacobsthalFormal
open JacobsthalLean

def nivEqual (a b : NIV) : Bool := (a.lo==b.lo) && (a.hi==b.hi)

theorem nivEqual_sound {a b : NIV} (h : nivEqual a b=true) : a=b := by
  cases a
  cases b
  simp_all [nivEqual]

def optionNivEqual (a : Option NIV) (b : NIV) : Bool :=
  match a with | none => false | some v => nivEqual v b

theorem optionNivEqual_sound {a : Option NIV} {b : NIV} (h : optionNivEqual a b=true) : a=some b := by
  cases a with
  | none => simp [optionNivEqual] at h
  | some v => exact congrArg some (nivEqual_sound h)

def artanhTrace (w2 : NIV) : ℕ → NIV → NIV → List (NIV × NIV) → Bool
  | _,_,_,[] => true
  | k,pwr,ser,(p,s)::ts =>
    nivEqual p (NIV.mul pwr w2) &&
      optionNivEqual (do let t ← NIV.divChecked p (NIV.ofNat (2*k+1)); pure (NIV.add ser t)) s &&
      artanhTrace w2 (k+1) p s ts

theorem artanhTrace_sound (w2 : NIV) (k : ℕ) (pwr ser : NIV) (ts : List (NIV × NIV))
    (h : artanhTrace w2 k pwr ser ts=true) :
    NIV.artanhLoop w2 k ts.length pwr ser=some ((ts.map Prod.snd).getLastD ser) := by
  induction ts generalizing k pwr ser with
  | nil => exact NIV.artanhLoop_zero w2 pwr ser k
  | cons v ts ih =>
    rcases v with ⟨p,s⟩
    simp only [artanhTrace,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hp,hs⟩,ht⟩ := h
    have hp := nivEqual_sound hp
    have hs := optionNivEqual_sound hs
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hs
    obtain ⟨t,hrt,hs⟩ := hs
    cases Option.some.inj hs
    simp only [List.length_cons,NIV.artanhLoop_succ,← hp,hrt,Option.bind_some,List.map_cons,List.getLastD_cons]
    exact ih (k+1) p (NIV.add ser t) ht


def certifiedLogOneTwo (c : LogSeriesCertificate) : Option NIV := do
  if c.arg.lo < ivScale ∨ 2*ivScale<c.arg.hi then none else do
  let num ← NIV.subChecked c.arg (NIV.ofNat 1)
  let w ← NIV.divChecked num (NIV.add c.arg (NIV.ofNat 1))
  if nivEqual w c.w=false ∨ c.trace.length≠9 then none else do
  if artanhTrace (NIV.mul c.w c.w) 1 c.w c.w c.trace then
    let ser := (c.trace.map Prod.snd).getLastD c.w
    some ⟨2*ser.lo,2*ser.hi+1000000000⟩
  else none

/- Abstract concrete interval operations for the certificate-equivalence proof,
   preserving both evaluator definitions through checked whole-function equality. -/
namespace CertificateRecurrence419
def abstractCertified (opMul : NIV → NIV → NIV) (opDiv : NIV → NIV → Option NIV)
    (opNat : Nat → NIV) (opAdd : NIV → NIV → NIV) (opSub : NIV → NIV → Option NIV)
    (opTrace : NIV → Nat → NIV → NIV → List (NIV × NIV) → Bool) (c : LogSeriesCertificate) : Option NIV := do
  if c.arg.lo < ivScale ∨ 2*ivScale<c.arg.hi then none else do
  let num ← opSub c.arg (opNat 1)
  let w ← opDiv num (opAdd c.arg (opNat 1))
  if nivEqual w c.w=false ∨ c.trace.length≠9 then none else do
  if opTrace (opMul c.w c.w) 1 c.w c.w c.trace then
    let ser := (c.trace.map Prod.snd).getLastD c.w
    some ⟨2*ser.lo,2*ser.hi+1000000000⟩
  else none


theorem abstractCertified_fun_eq : JacobsthalFormal.certifiedLogOneTwo = abstractCertified JacobsthalLean.NIV.mul JacobsthalLean.NIV.divChecked JacobsthalLean.NIV.ofNat JacobsthalLean.NIV.add JacobsthalLean.NIV.subChecked JacobsthalFormal.artanhTrace := by
  delta JacobsthalFormal.certifiedLogOneTwo abstractCertified
  rfl

def abstractLog (opMul : NIV → NIV → NIV) (opDiv : NIV → NIV → Option NIV)
    (opNat : Nat → NIV) (opAdd : NIV → NIV → NIV) (opSub : NIV → NIV → Option NIV)
    (opLoop : NIV → Nat → Nat → NIV → NIV → Option NIV) (a : NIV) : Option NIV := do
  if a.lo < ivScale ∨ 2*ivScale < a.hi then none else do
  let num ← opSub a (opNat 1)
  let w ← opDiv num (opAdd a (opNat 1))
  let ser ← opLoop (opMul w w) 1 9 w w
  pure ⟨2*ser.lo,2*ser.hi+1000000000⟩


theorem abstractLog_fun_eq : JacobsthalFormal.logOneTwo = abstractLog JacobsthalLean.NIV.mul JacobsthalLean.NIV.divChecked JacobsthalLean.NIV.ofNat JacobsthalLean.NIV.add JacobsthalLean.NIV.subChecked JacobsthalLean.NIV.artanhLoop := by
  delta JacobsthalFormal.logOneTwo abstractLog
  rfl

theorem abstract_eq (opMul : NIV → NIV → NIV)
    (opDiv : NIV → NIV → Option NIV)
    (opNat : Nat → NIV)
    (opAdd : NIV → NIV → NIV)
    (opSub : NIV → NIV → Option NIV)
    (opTrace : NIV → Nat → NIV → NIV → List (NIV × NIV) → Bool)
    (opLoop : NIV → Nat → Nat → NIV → NIV → Option NIV)
    (htrace : ∀ (w2 : NIV) (k : Nat) (pwr ser : NIV) (ts : List (NIV × NIV)),
      opTrace w2 k pwr ser ts = true →
      opLoop w2 k ts.length pwr ser = some ((ts.map Prod.snd).getLastD ser))
    {c : LogSeriesCertificate} {out : NIV}
    (he : abstractCertified opMul opDiv opNat opAdd opSub opTrace c = some out) :
    abstractLog opMul opDiv opNat opAdd opSub opLoop c.arg = some out := by
  unfold abstractCertified at he
  split at he
  next h => contradiction
  next hg =>
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at he
    obtain ⟨num,hn,w,hw,he⟩ := he
    split at he
    next h => contradiction
    next h =>
      have hww : w=c.w := by
        apply nivEqual_sound
        cases hh : nivEqual w c.w <;> simp_all
      have hlen : c.trace.length=9 := by tauto
      split at he
      next ht =>
        have hs := htrace (opMul c.w c.w) 1 c.w c.w c.trace ht
        rw [hlen] at hs
        delta abstractLog
        simp only [if_neg hg,hn,hw,Option.bind_eq_bind,Option.bind,hww,hs]
        exact he
      next h => contradiction

end CertificateRecurrence419

theorem certifiedLogOneTwo_eq {c : LogSeriesCertificate} {out : NIV}
    (he : certifiedLogOneTwo c=some out) : logOneTwo c.arg=some out := by
  exact (congrFun CertificateRecurrence419.abstractLog_fun_eq c.arg).trans
    (CertificateRecurrence419.abstract_eq JacobsthalLean.NIV.mul JacobsthalLean.NIV.divChecked JacobsthalLean.NIV.ofNat JacobsthalLean.NIV.add JacobsthalLean.NIV.subChecked artanhTrace NIV.artanhLoop artanhTrace_sound
      ((congrFun CertificateRecurrence419.abstractCertified_fun_eq c).symm.trans he))

theorem certifiedLogOneTwo_sound {c : LogSeriesCertificate} {out : NIV} {y : ℝ}
    (hy : Encloses c.arg y) (he : certifiedLogOneTwo c=some out) : Encloses out (Real.log y) :=
  encloses_logOneTwo hy (certifiedLogOneTwo_eq he)

end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.CertifiedFastLogarithm
namespace JacobsthalFormal
open JacobsthalLean
def certifiedLogTwoData : LogSeriesCertificate := ⟨⟨2000000000000000000,2000000000000000000⟩,⟨333333333333333333,333333333333333334⟩,[(⟨37037037037037036,37037037037037038⟩,⟨345679012345679011,345679012345679014⟩), (⟨4115226337448559,4115226337448560⟩,⟨346502057613168722,346502057613168726⟩), (⟨457247370827617,457247370827618⟩,⟨346567378666144095,346567378666144100⟩), (⟨50805263425290,50805263425291⟩,⟨346573023695413571,346573023695413577⟩), (⟨5645029269476,5645029269477⟩,⟨346573536879892614,346573536879892621⟩), (⟨627225474386,627225474387⟩,⟨346573585128006028,346573585128006036⟩), (⟨69691719376,69691719377⟩,⟨346573589774120653,346573589774120662⟩), (⟨7743524375,7743524376⟩,⟨346573590229622086,346573590229622096⟩), (⟨860391597,860391598⟩,⟨346573590274905854,346573590274905865⟩)],⟨693147180549811708,693147181549811730⟩,0⟩
def certifiedLogTwo : NIV := ⟨693147180549811708,693147181549811730⟩
theorem certifiedLogTwo_checked : certifiedLogOneTwo certifiedLogTwoData=some certifiedLogTwo := by decide +kernel
theorem certifiedLogTwo_sound : Encloses certifiedLogTwo (Real.log 2) :=
  certifiedLogOneTwo_sound (by simpa [certifiedLogTwoData, NIV.ofNat, ivScale] using encloses_ofNat 2) certifiedLogTwo_checked
def certifiedFastLogNat (p : ℕ) (c : LogSeriesCertificate) : Option NIV := do
  if optionNivEqual (NIV.frac p (2^c.shift)) c.arg=false then none else do
  let l ← certifiedLogOneTwo c
  let out := NIV.add (NIV.mul (NIV.ofNat c.shift) certifiedLogTwo) l
  if nivEqual out c.value then some c.value else none

theorem certifiedFastLogNat_sound {p : ℕ} {c : LogSeriesCertificate} {out : NIV}
    (hp : 0<p) (he : certifiedFastLogNat p c=some out) : Encloses out (Real.log p) := by
  unfold certifiedFastLogNat at he
  split at he
  next h => contradiction
  next h =>
    have ha : NIV.frac p (2^c.shift)=some c.arg := by
      apply optionNivEqual_sound
      cases hh : optionNivEqual (NIV.frac p (2^c.shift)) c.arg <;> simp_all
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at he
    obtain ⟨l,hl,ho⟩ := he
    split at ho
    next hv =>
      have heqv := nivEqual_sound hv
      cases Option.some.inj ho
      have hla := certifiedLogOneTwo_sound (encloses_frac ha) hl
      have h := encloses_add (encloses_mul (encloses_ofNat c.shift) certifiedLogTwo_sound) hla
      have hpR : (0:ℝ)<p := by exact_mod_cast hp
      have heq : (c.shift:ℝ)*Real.log 2+Real.log ((p:ℝ)/(2^c.shift:ℕ))=Real.log p := by
        push_cast
        rw [Real.log_div hpR.ne' (by positivity),Real.log_pow]
        ring
      rw [heq,heqv] at h
      exact h
    next hbad => contradiction
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.PrimePowerUpperLogsV215
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3200000
namespace JacobsthalFormal
open JacobsthalLean

def primePowerUpperLogData2 : LogSeriesCertificate := ⟨⟨1000000000000000000,1000000000000000000⟩,⟨0,0⟩,[(⟨0,0⟩,⟨0,0⟩), (⟨0,0⟩,⟨0,0⟩), (⟨0,0⟩,⟨0,0⟩), (⟨0,0⟩,⟨0,0⟩), (⟨0,0⟩,⟨0,0⟩), (⟨0,0⟩,⟨0,0⟩), (⟨0,0⟩,⟨0,0⟩), (⟨0,0⟩,⟨0,0⟩), (⟨0,0⟩,⟨0,0⟩)],⟨693147180549811708,693147182549811730⟩,1⟩

theorem primePowerUpperLog2_checked : certifiedFastLogNat 2 primePowerUpperLogData2 = some ⟨693147180549811708,693147182549811730⟩ := by
  decide +kernel

theorem primePowerUpperLog2_bounds : (693147/1000000:ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (693148/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 2) primePowerUpperLog2_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith

def primePowerUpperLogData3 : LogSeriesCertificate := ⟨⟨1500000000000000000,1500000000000000000⟩,⟨200000000000000000,200000000000000000⟩,[(⟨8000000000000000,8000000000000000⟩,⟨202666666666666666,202666666666666667⟩), (⟨320000000000000,320000000000000⟩,⟨202730666666666666,202730666666666667⟩), (⟨12800000000000,12800000000000⟩,⟨202732495238095237,202732495238095239⟩), (⟨512000000000,512000000000⟩,⟨202732552126984125,202732552126984128⟩), (⟨20480000000,20480000000⟩,⟨202732553988802306,202732553988802310⟩), (⟨819200000,819200000⟩,⟨202732554051817690,202732554051817695⟩), (⟨32768000,32768000⟩,⟨202732554054002223,202732554054002229⟩), (⟨1310720,1310720⟩,⟨202732554054079324,202732554054079331⟩), (⟨52428,52429⟩,⟨202732554054082083,202732554054082091⟩)],⟨1098612288657975874,1098612290657975912⟩,1⟩

theorem primePowerUpperLog3_checked : certifiedFastLogNat 3 primePowerUpperLogData3 = some ⟨1098612288657975874,1098612290657975912⟩ := by
  decide +kernel

theorem primePowerUpperLog3_bounds : (1098612/1000000:ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (1098613/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 3) primePowerUpperLog3_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith

def primePowerUpperLogData5 : LogSeriesCertificate := ⟨⟨1250000000000000000,1250000000000000000⟩,⟨111111111111111111,111111111111111112⟩,[(⟨1371742112482853,1371742112482854⟩,⟨111568358481938728,111568358481938730⟩), (⟨16935087808430,16935087808431⟩,⟨111571745499500414,111571745499500417⟩), (⟨209075158128,209075158129⟩,⟨111571775367380146,111571775367380150⟩), (⟨2581174791,2581174792⟩,⟨111571775654177345,111571775654177350⟩), (⟨31866355,31866356⟩,⟨111571775657074286,111571775657074292⟩), (⟨393411,393412⟩,⟨111571775657104548,111571775657104555⟩), (⟨4856,4857⟩,⟨111571775657104871,111571775657104879⟩), (⟨59,60⟩,⟨111571775657104874,111571775657104883⟩), (⟨0,1⟩,⟨111571775657104874,111571775657104884⟩)],⟨1609437912413833164,1609437915413833228⟩,2⟩

theorem primePowerUpperLog5_checked : certifiedFastLogNat 5 primePowerUpperLogData5 = some ⟨1609437912413833164,1609437915413833228⟩ := by
  decide +kernel

theorem primePowerUpperLog5_bounds : (1609437/1000000:ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ (1609438/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 5) primePowerUpperLog5_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith

def primePowerUpperLogData7 : LogSeriesCertificate := ⟨⟨1750000000000000000,1750000000000000000⟩,⟨272727272727272727,272727272727272728⟩,[(⟨20285499624342599,20285499624342600⟩,⟨279489105935386926,279489105935386928⟩), (⟨1508838815033747,1508838815033748⟩,⟨279790873698393675,279790873698393678⟩), (⟨112227680457055,112227680457056⟩,⟨279806906224173254,279806906224173258⟩), (⟨8347513422425,8347513422426⟩,⟨279807833725664634,279807833725664639⟩), (⟨620889428114,620889428115⟩,⟨279807890170158098,279807890170158104⟩), (⟨46181858289,46181858290⟩,⟨279807893722608735,279807893722608742⟩), (⟨3435014252,3435014253⟩,⟨279807893951609685,279807893951609693⟩), (⟨255496927,255496928⟩,⟨279807893966638916,279807893966638925⟩), (⟨19003903,19003904⟩,⟨279807893967639121,279807893967639131⟩)],⟨1945910149034901658,1945910152034901722⟩,2⟩

theorem primePowerUpperLog7_checked : certifiedFastLogNat 7 primePowerUpperLogData7 = some ⟨1945910149034901658,1945910152034901722⟩ := by
  decide +kernel

theorem primePowerUpperLog7_bounds : (1945910/1000000:ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ (1945911/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 7) primePowerUpperLog7_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith

def primePowerUpperLogData11 : LogSeriesCertificate := ⟨⟨1375000000000000000,1375000000000000000⟩,⟨157894736842105263,157894736842105264⟩,[(⟨3936433882490158,3936433882490160⟩,⟨159206881469601982,159206881469601984⟩), (⟨98138240837704,98138240837705⟩,⟨159226509117769522,159226509117769525⟩), (⟨2446659743876,2446659743877⟩,⟨159226858640590075,159226858640590079⟩), (⟨60997057326,60997057327⟩,⟨159226865418040889,159226865418040894⟩), (⟨1520702260,1520702261⟩,⟨159226865556286549,159226865556286555⟩), (⟨37912244,37912245⟩,⟨159226865559202875,159226865559202882⟩), (⟨945180,945181⟩,⟨159226865559265887,159226865559265895⟩), (⟨23564,23565⟩,⟨159226865559267273,159226865559267282⟩), (⟨587,588⟩,⟨159226865559267303,159226865559267313⟩)],⟨2397895272767969730,2397895276767969816⟩,3⟩

theorem primePowerUpperLog11_checked : certifiedFastLogNat 11 primePowerUpperLogData11 = some ⟨2397895272767969730,2397895276767969816⟩ := by
  decide +kernel

theorem primePowerUpperLog11_bounds : (2397895/1000000:ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ (2397896/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 11) primePowerUpperLog11_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith

def primePowerUpperLogData13 : LogSeriesCertificate := ⟨⟨1625000000000000000,1625000000000000000⟩,⟨238095238095238095,238095238095238096⟩,[(⟨13497462477054313,13497462477054315⟩,⟨242594392254256199,242594392254256201⟩), (⟨765162271941854,765162271941855⟩,⟨242747424708644569,242747424708644572⟩), (⟨43376546028449,43376546028450⟩,⟨242753621358077204,242753621358077208⟩), (⟨2458987870093,2458987870094⟩,⟨242753894578951658,242753894578951663⟩), (⟨139398405334,139398405335⟩,⟨242753907251533961,242753907251533967⟩), (⟨7902403930,7902403931⟩,⟨242753907859411186,242753907859411193⟩), (⟨447982082,447982083⟩,⟨242753907889276658,242753907889276666⟩), (⟨25395809,25395810⟩,⟨242753907890770529,242753907890770538⟩), (⟨1439671,1439672⟩,⟨242753907890846301,242753907890846311⟩)],⟨2564949357431127726,2564949361431127812⟩,3⟩

theorem primePowerUpperLog13_checked : certifiedFastLogNat 13 primePowerUpperLogData13 = some ⟨2564949357431127726,2564949361431127812⟩ := by
  decide +kernel

theorem primePowerUpperLog13_bounds : (2564949/1000000:ℝ) ≤ Real.log 13 ∧ Real.log 13 ≤ (2564950/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 13) primePowerUpperLog13_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith

def primePowerUpperLogData17 : LogSeriesCertificate := ⟨⟨1062500000000000000,1062500000000000000⟩,⟨30303030303030303,30303030303030304⟩,[(⟨27826474107465,27826474107466⟩,⟨30312305794399458,30312305794399460⟩), (⟨25552317821,25552317822⟩,⟨30312310904863022,30312310904863025⟩), (⟨23464020,23464021⟩,⟨30312310908215024,30312310908215028⟩), (⟨21546,21547⟩,⟨30312310908217418,30312310908217423⟩), (⟨19,20⟩,⟨30312310908217419,30312310908217425⟩), (⟨0,1⟩,⟨30312310908217419,30312310908217426⟩), (⟨0,1⟩,⟨30312310908217419,30312310908217427⟩), (⟨0,1⟩,⟨30312310908217419,30312310908217428⟩), (⟨0,1⟩,⟨30312310908217419,30312310908217429⟩)],⟨2833213344015681670,2833213349015681778⟩,4⟩

theorem primePowerUpperLog17_checked : certifiedFastLogNat 17 primePowerUpperLogData17 = some ⟨2833213344015681670,2833213349015681778⟩ := by
  decide +kernel

theorem primePowerUpperLog17_bounds : (2833213/1000000:ℝ) ≤ Real.log 17 ∧ Real.log 17 ≤ (2833214/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 17) primePowerUpperLog17_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith

def primePowerUpperLogData19 : LogSeriesCertificate := ⟨⟨1187500000000000000,1187500000000000000⟩,⟨85714285714285714,85714285714285715⟩,[(⟨629737609329446,629737609329447⟩,⟨85924198250728862,85924198250728864⟩), (⟨4626643660379,4626643660380⟩,⟨85925123579460937,85925123579460940⟩), (⟨33991667708,33991667709⟩,⟨85925128435413466,85925128435413470⟩), (⟨249734701,249734702⟩,⟨85925128463161766,85925128463161771⟩), (⟨1834785,1834786⟩,⟨85925128463328564,85925128463328570⟩), (⟨13480,13481⟩,⟨85925128463329600,85925128463329607⟩), (⟨99,100⟩,⟨85925128463329606,85925128463329614⟩), (⟨0,1⟩,⟨85925128463329606,85925128463329615⟩), (⟨0,1⟩,⟨85925128463329606,85925128463329616⟩)],⟨2944438979125906044,2944438984125906152⟩,4⟩

theorem primePowerUpperLog19_checked : certifiedFastLogNat 19 primePowerUpperLogData19 = some ⟨2944438979125906044,2944438984125906152⟩ := by
  decide +kernel

theorem primePowerUpperLog19_bounds : (2944438/1000000:ℝ) ≤ Real.log 19 ∧ Real.log 19 ≤ (2944439/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 19) primePowerUpperLog19_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith

def primePowerUpperLogData23 : LogSeriesCertificate := ⟨⟨1437500000000000000,1437500000000000000⟩,⟨179487179487179487,179487179487179488⟩,[(⟨5782295723124125,5782295723124126⟩,⟨181414611394887528,181414611394887530⟩), (⟨186280401336674,186280401336675⟩,⟨181451867475154862,181451867475154865⟩), (⟨6001143764297,6001143764298⟩,⟨181452724781406904,181452724781406908⟩), (⟨193330732709,193330732710⟩,⟨181452746262599427,181452746262599432⟩), (⟨6228274755,6228274756⟩,⟨181452746828806222,181452746828806228⟩), (⟨200647904,200647905⟩,⟨181452746844240676,181452746844240683⟩), (⟨6464002,6464003⟩,⟨181452746844671609,181452746844671617⟩), (⟨208242,208243⟩,⟨181452746844683858,181452746844683867⟩), (⟨6708,6709⟩,⟨181452746844684211,181452746844684221⟩)],⟨3135494215888615254,3135494220888615362⟩,4⟩

theorem primePowerUpperLog23_checked : certifiedFastLogNat 23 primePowerUpperLogData23 = some ⟨3135494215888615254,3135494220888615362⟩ := by
  decide +kernel

theorem primePowerUpperLog23_bounds : (3135494/1000000:ℝ) ≤ Real.log 23 ∧ Real.log 23 ≤ (3135495/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 23) primePowerUpperLog23_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith

def primePowerUpperLogData29 : LogSeriesCertificate := ⟨⟨1812500000000000000,1812500000000000000⟩,⟨288888888888888888,288888888888888889⟩,[(⟨24109739368998627,24109739368998629⟩,⟨296925468678555097,296925468678555099⟩), (⟨2012121458449761,2012121458449763⟩,⟨297327892970245049,297327892970245052⟩), (⟨167925198260745,167925198260746⟩,⟨297351882284282298,297351882284282302⟩), (⟨14014498027686,14014498027687⟩,⟨297353439450729818,297353439450729823⟩), (⟨1169605020582,1169605020583⟩,⟨297353545778458961,297353545778458967⟩), (⟨97611480730,97611480731⟩,⟨297353553287034401,297353553287034408⟩), (⟨8146340860,8146340862⟩,⟨297353553830123791,297353553830123799⟩), (⟨679867459,679867460⟩,⟨297353553870115994,297353553870116003⟩), (⟨56739555,56739556⟩,⟨297353553873102286,297353553873102296⟩)],⟨3367295829945451404,3367295834945451512⟩,4⟩

theorem primePowerUpperLog29_checked : certifiedFastLogNat 29 primePowerUpperLogData29 = some ⟨3367295829945451404,3367295834945451512⟩ := by
  decide +kernel

theorem primePowerUpperLog29_bounds : (3367295/1000000:ℝ) ≤ Real.log 29 ∧ Real.log 29 ≤ (3367296/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 29) primePowerUpperLog29_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith

def primePowerUpperLogData31 : LogSeriesCertificate := ⟨⟨1937500000000000000,1937500000000000000⟩,⟨319148936170212765,319148936170212766⟩,[(⟨32507247912312300,32507247912312301⟩,⟨329984685474316865,329984685474316867⟩), (⟨3311059656075268,3311059656075269⟩,⟨330646897405531918,330646897405531921⟩), (⟨337251436223148,337251436223149⟩,⟨330695076182135224,330695076182135228⟩), (⟨34351096944412,34351096944414⟩,⟨330698892970684603,330698892970684608⟩), (⟨3498866823219,3498866823221⟩,⟨330699211049486713,330699211049486719⟩), (⟨356380731201,356380731202⟩,⟨330699238463389113,330699238463389120⟩), (⟨36299531245,36299531246⟩,⟨330699240883357862,330699240883357870⟩), (⟨3697326632,3697326633⟩,⟨330699241100847663,330699241100847672⟩), (⟨376595062,376595063⟩,⟨330699241120668455,330699241120668465⟩)],⟨3433987204440583742,3433987209440583850⟩,4⟩

theorem primePowerUpperLog31_checked : certifiedFastLogNat 31 primePowerUpperLogData31 = some ⟨3433987204440583742,3433987209440583850⟩ := by
  decide +kernel

theorem primePowerUpperLog31_bounds : (3433987/1000000:ℝ) ≤ Real.log 31 ∧ Real.log 31 ≤ (3433988/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 31) primePowerUpperLog31_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith

def primePowerUpperLogData37 : LogSeriesCertificate := ⟨⟨1156250000000000000,1156250000000000000⟩,⟨72463768115942028,72463768115942029⟩,[(⟨380507078953696,380507078953697⟩,⟨72590603808926593,72590603808926595⟩), (⟨1998041792447,1998041792448⟩,⟨72591003417285082,72591003417285085⟩), (⟨10491712835,10491712836⟩,⟨72591004916101201,72591004916101205⟩), (⟨55091959,55091960⟩,⟨72591004922222529,72591004922222534⟩), (⟨289287,289288⟩,⟨72591004922248827,72591004922248833⟩), (⟨1519,1520⟩,⟨72591004922248943,72591004922248950⟩), (⟨7,8⟩,⟨72591004922248943,72591004922248951⟩), (⟨0,1⟩,⟨72591004922248943,72591004922248952⟩), (⟨0,1⟩,⟨72591004922248943,72591004922248953⟩)],⟨3610917912593556426,3610917918593556556⟩,5⟩

theorem primePowerUpperLog37_checked : certifiedFastLogNat 37 primePowerUpperLogData37 = some ⟨3610917912593556426,3610917918593556556⟩ := by
  decide +kernel

theorem primePowerUpperLog37_bounds : (3610917/1000000:ℝ) ≤ Real.log 37 ∧ Real.log 37 ≤ (3610918/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 37) primePowerUpperLog37_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith

def primePowerUpperLogData41 : LogSeriesCertificate := ⟨⟨1281250000000000000,1281250000000000000⟩,⟨123287671232876712,123287671232876713⟩,[(⟨1873954094551137,1873954094551138⟩,⟨123912322597727091,123912322597727093⟩), (⟨28483820915489,28483820915490⟩,⟨123918019361910188,123918019361910191⟩), (⟨432949801868,432949801869⟩,⟨123918081211881883,123918081211881887⟩), (⟨6580771993,6580771994⟩,⟨123918081943078771,123918081943078776⟩), (⟨100026746,100026747⟩,⟨123918081952172111,123918081952172117⟩), (⟨1520391,1520392⟩,⟨123918081952289064,123918081952289071⟩), (⟨23109,23110⟩,⟨123918081952290604,123918081952290612⟩), (⟨351,352⟩,⟨123918081952290624,123918081952290633⟩), (⟨5,6⟩,⟨123918081952290624,123918081952290634⟩)],⟨3713572066653639788,3713572072653639918⟩,5⟩

theorem primePowerUpperLog41_checked : certifiedFastLogNat 41 primePowerUpperLogData41 = some ⟨3713572066653639788,3713572072653639918⟩ := by
  decide +kernel

theorem primePowerUpperLog41_bounds : (3713572/1000000:ℝ) ≤ Real.log 41 ∧ Real.log 41 ≤ (3713573/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 41) primePowerUpperLog41_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith

def primePowerUpperLogData43 : LogSeriesCertificate := ⟨⟨1343750000000000000,1343750000000000000⟩,⟨146666666666666666,146666666666666667⟩,[(⟨3154962962962962,3154962962962964⟩,⟨147718320987654320,147718320987654322⟩), (⟨67866758847736,67866758847737⟩,⟨147731894339423867,147731894339423870⟩), (⟨1459889390324,1459889390325⟩,⟨147732102895051056,147732102895051060⟩), (⟨31403842885,31403842886⟩,⟨147732106384366932,147732106384366937⟩), (⟨675531553,675531554⟩,⟨147732106445778891,147732106445778897⟩), (⟨14531434,14531435⟩,⟨147732106446896693,147732106446896700⟩), (⟨312587,312588⟩,⟨147732106446917532,147732106446917540⟩), (⟨6724,6725⟩,⟨147732106446917927,147732106446917936⟩), (⟨144,145⟩,⟨147732106446917934,147732106446917944⟩)],⟨3761200115642894408,3761200121642894538⟩,5⟩

theorem primePowerUpperLog43_checked : certifiedFastLogNat 43 primePowerUpperLogData43 = some ⟨3761200115642894408,3761200121642894538⟩ := by
  decide +kernel

theorem primePowerUpperLog43_bounds : (3761200/1000000:ℝ) ≤ Real.log 43 ∧ Real.log 43 ≤ (3761201/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 43) primePowerUpperLog43_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith

def primePowerUpperLogData47 : LogSeriesCertificate := ⟨⟨1468750000000000000,1468750000000000000⟩,⟨189873417721518987,189873417721518988⟩,[(⟨6845300270364007,6845300270364008⟩,⟨192155184478306989,192155184478306991⟩), (⟨246786181834946,246786181834947⟩,⟨192204541714673978,192204541714673981⟩), (⟨8897114390780,8897114390781⟩,⟨192205812731015518,192205812731015522⟩), (⟨320758009601,320758009602⟩,⟨192205848370794362,192205848370794367⟩), (⟨11563940419,11563940420⟩,⟨192205849422061672,192205849422061678⟩), (⟨416902194,416902195⟩,⟨192205849454131071,192205849454131078⟩), (⟨15030122,15030123⟩,⟨192205849455133079,192205849455133087⟩), (⟨541864,541865⟩,⟨192205849455164953,192205849455164962⟩), (⟨19535,19536⟩,⟨192205849455165981,192205849455165991⟩)],⟨3850147601659390502,3850147607659390632⟩,5⟩

theorem primePowerUpperLog47_checked : certifiedFastLogNat 47 primePowerUpperLogData47 = some ⟨3850147601659390502,3850147607659390632⟩ := by
  decide +kernel

theorem primePowerUpperLog47_bounds : (3850147/1000000:ℝ) ≤ Real.log 47 ∧ Real.log 47 ≤ (3850148/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 47) primePowerUpperLog47_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith

def primePowerUpperLogData4 : LogSeriesCertificate := ⟨⟨1000000000000000000,1000000000000000000⟩,⟨0,0⟩,[(⟨0,0⟩,⟨0,0⟩), (⟨0,0⟩,⟨0,0⟩), (⟨0,0⟩,⟨0,0⟩), (⟨0,0⟩,⟨0,0⟩), (⟨0,0⟩,⟨0,0⟩), (⟨0,0⟩,⟨0,0⟩), (⟨0,0⟩,⟨0,0⟩), (⟨0,0⟩,⟨0,0⟩), (⟨0,0⟩,⟨0,0⟩)],⟨1386294361099623416,1386294364099623460⟩,2⟩

theorem primePowerUpperLog4_checked : certifiedFastLogNat 4 primePowerUpperLogData4 = some ⟨1386294361099623416,1386294364099623460⟩ := by
  decide +kernel

theorem primePowerUpperLog4_bounds : (1386294/1000000:ℝ) ≤ Real.log 4 ∧ Real.log 4 ≤ (1386295/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 4) primePowerUpperLog4_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith

def primePowerUpperLogData36288 : LogSeriesCertificate := ⟨⟨1107421875000000000,1107421875000000000⟩,⟨50973123262279888,50973123262279889⟩,[(⟨132441391317086,132441391317088⟩,⟨51017270392718916,51017270392718919⟩), (⟨344117076047,344117076048⟩,⟨51017339216134125,51017339216134129⟩), (⟨894105391,894105392⟩,⟨51017339343863466,51017339343863471⟩), (⟨2323117,2323118⟩,⟨51017339344121590,51017339344121596⟩), (⟨6036,6037⟩,⟨51017339344122138,51017339344122145⟩), (⟨15,16⟩,⟨51017339344122139,51017339344122147⟩), (⟨0,1⟩,⟨51017339344122139,51017339344122148⟩), (⟨0,1⟩,⟨51017339344122139,51017339344122149⟩), (⟨0,1⟩,⟨51017339344122139,51017339344122150⟩)],⟨10499242386935419898,10499242402935420250⟩,15⟩

theorem primePowerUpperLog36288_checked : certifiedFastLogNat 36288 primePowerUpperLogData36288 = some ⟨10499242386935419898,10499242402935420250⟩ := by
  decide +kernel

theorem primePowerUpperLog36288_bounds : (10499242/1000000:ℝ) ≤ Real.log 36288 ∧ Real.log 36288 ≤ (10499243/1000000:ℝ) := by
  have h := certifiedFastLogNat_sound (by norm_num : 0 < 36288) primePowerUpperLog36288_checked
  norm_num [Encloses, ivScale] at h
  constructor <;> linarith
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.PrimeThirtyAsymptoticV215
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

def primeThirtyConstant : ℝ := Real.log 2/2+Real.log 3/3+Real.log 5/5-Real.log 30/30

theorem primeThirty_log30 : Real.log 30=Real.log 2+Real.log 3+Real.log 5 := by
  rw [show (30:ℝ)=2*3*5 by norm_num,Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]

theorem primeThirtyConstant_bounds : (92/100:ℝ)≤primeThirtyConstant ∧ primeThirtyConstant≤921293/1000000 := by
  unfold primeThirtyConstant
  rw [primeThirty_log30]
  have h2 := primePowerUpperLog2_bounds
  have h3 := primePowerUpperLog3_bounds
  have h5 := primePowerUpperLog5_bounds
  constructor <;> linarith

theorem primeThirty_main_identity {x : ℝ} (hx : 0<x) :
    factorialMain x+factorialMain (x/30)-factorialMain (x/2)-factorialMain (x/3)-factorialMain (x/5)=
      primeThirtyConstant*x := by
  unfold factorialMain primeThirtyConstant
  rw [Real.log_div hx.ne' (by norm_num : (30:ℝ)≠0),
    Real.log_div hx.ne' (by norm_num : (2:ℝ)≠0),
    Real.log_div hx.ne' (by norm_num : (3:ℝ)≠0),
    Real.log_div hx.ne' (by norm_num : (5:ℝ)≠0)]
  ring

/-- Explicit linear main term, with only a logarithmic error. -/
theorem primeThirtyFactorial_bounds {n : ℕ} (hn : 30≤n) :
    primeThirtyConstant*n-1-5*Real.log (n:ℝ)≤primeThirtyFactorial n ∧
    primeThirtyFactorial n≤primeThirtyConstant*n-1+5*Real.log (n:ℝ) := by
  have h1 := log_factorial_div_bounds (n := n) (k := 1) (by decide) (by omega)
  have h2 := log_factorial_div_bounds (n := n) (k := 2) (by decide) (by omega)
  have h3 := log_factorial_div_bounds (n := n) (k := 3) (by decide) (by omega)
  have h5 := log_factorial_div_bounds (n := n) (k := 5) (by decide) (by omega)
  have h30 := log_factorial_div_bounds (n := n) (k := 30) (by decide) hn
  simp only [Nat.div_one,Nat.cast_one,div_one] at h1
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hlog (k : ℝ) (hk : 1≤k) : Real.log ((n:ℝ)/k)≤Real.log (n:ℝ) := by
    apply Real.log_le_log (div_pos hn0 (by linarith))
    exact (div_le_self hn0.le hk)
  have l2 := hlog 2 (by norm_num)
  have l3 := hlog 3 (by norm_num)
  have l5 := hlog 5 (by norm_num)
  have l30 := hlog 30 (by norm_num)
  have he := primeThirty_main_identity hn0
  unfold primeThirtyFactorial
  constructor <;> norm_cast at h1 h2 h3 h5 h30 <;> linarith

theorem primePsiNat_thirty_lower {n : ℕ} (hn : 30≤n) :
    primeThirtyConstant*n-1-5*Real.log (n:ℝ)≤primePsiNat n :=
  (primeThirtyFactorial_bounds hn).1.trans (primeThirtyFactorial_le_psi n)

end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.PrimeThirtyPsiBoundV215
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

theorem primePsiNat_le_n_log (n : ℕ) : primePsiNat n≤(n:ℝ)*Real.log n := by
  have he : primePsiNat n=∑ i ∈ Finset.range n, ArithmeticFunction.vonMangoldt (i+1) := by
    unfold primePsiNat
    rw [Finset.sum_range_succ']
    simp
  rw [he]
  calc
    _≤∑ _i ∈ Finset.range n, Real.log (n:ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply ArithmeticFunction.vonMangoldt_le_log.trans
      apply Real.log_le_log (by positivity : (0:ℝ)<(i+1:ℕ))
      exact_mod_cast (show i+1≤n by have := Finset.mem_range.mp hi; omega)
    _=_ := by simp

theorem primeThirty_scale_ge_one : (1:ℝ)≤(6/5)*primeThirtyConstant := by
  have h := primeThirtyConstant_bounds.1
  linarith

theorem primeThirty_log6_lower : (3/2:ℝ)≤Real.log 6 := by
  rw [show (6:ℝ)=2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have h2 := primePowerUpperLog2_bounds.1
  have h3 := primePowerUpperLog3_bounds.1
  linarith

theorem primePsiNat_thirty_upper_small {n : ℕ} (hn : n<30) :
    primePsiNat n≤(6/5)*primeThirtyConstant*n+2*(Real.log (n:ℝ)+1)^2+35 := by
  by_cases hn0 : n=0
  · subst n
    norm_num [primePsiNat]
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hL0 := Real.log_nonneg hn1
  have hL : Real.log (n:ℝ)≤7/2 := by
    have h := Real.log_le_log (by linarith : (0:ℝ)<n) (show (n:ℝ)≤30 by exact_mod_cast (show n≤30 by omega))
    rw [primeThirty_log30] at h
    have h2 := primePowerUpperLog2_bounds.2
    have h3 := primePowerUpperLog3_bounds.2
    have h5 := primePowerUpperLog5_bounds.2
    linarith
  have hlin := mul_le_mul_of_nonneg_right primeThirty_scale_ge_one (show (0:ℝ)≤n by positivity)
  have hpsi := primePsiNat_le_n_log n
  have hn30 : (n:ℝ)≤30 := by exact_mod_cast (show n≤30 by omega)
  by_cases hL1 : Real.log (n:ℝ)≤1
  · have hm := mul_le_mul_of_nonneg_left hL1 (show (0:ℝ)≤n by positivity)
    nlinarith [sq_nonneg (Real.log (n:ℝ)+1)]
  · have hm := mul_le_mul_of_nonneg_right hn30 (show 0≤Real.log (n:ℝ)-1 by linarith)
    nlinarith [sq_nonneg (Real.log (n:ℝ)-7/2)]

/-- The sixth-scale recurrence gives an explicit global bound, with logarithmic-square error. -/
theorem primePsiNat_thirty_upper (n : ℕ) :
    primePsiNat n≤(6/5)*primeThirtyConstant*n+2*(Real.log (n:ℝ)+1)^2+35 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n<30
    · exact primePsiNat_thirty_upper_small hn
    have hn30 : 30≤n := by omega
    have hq : 1≤n/6 := (Nat.le_div_iff_mul_le (by decide : 0<6)).mpr (by omega)
    have hq0 : (0:ℝ)<(n/6:ℕ) := by exact_mod_cast (show 0<n/6 by omega)
    have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hi := ih (n/6) (Nat.div_lt_self (by omega) (by decide))
    have hqle : ((n/6:ℕ):ℝ)≤(n:ℝ)/6 := Nat.cast_div_le
    have hlogs := Real.log_le_log hq0 hqle
    rw [Real.log_div hn0.ne' (by norm_num : (6:ℝ)≠0)] at hlogs
    have hqlog : 0≤Real.log ((n/6:ℕ):ℝ)+1 := by
      have := Real.log_nonneg (show (1:ℝ)≤(n/6:ℕ) by exact_mod_cast hq)
      linarith
    have hlog : Real.log ((n/6:ℕ):ℝ)+1≤Real.log (n:ℝ)-1/2 := by
      have := primeThirty_log6_lower
      linarith
    have hsq := pow_le_pow_left₀ hqlog hlog 2
    have hlin := mul_le_mul_of_nonneg_left hqle (show 0≤(6/5)*primeThirtyConstant by have := primeThirty_scale_ge_one; linarith)
    have hrec := primePsiNat_sixth_recurrence n
    have hA := (primeThirtyFactorial_bounds hn30).2
    have hL0 := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega))
    nlinarith

theorem primeThetaNat_thirty_upper (n : ℕ) :
    primeThetaNat n≤(6/5)*primeThirtyConstant*n+2*(Real.log (n:ℝ)+1)^2+35 :=
  (primeThetaNat_le_primePsiNat n).trans (primePsiNat_thirty_upper n)

end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.PrimePowerUpperV215
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- Higher prime powers retained in Legendre's formula. -/
def primePowerFloorCredit (P : Finset ℕ) (k n : ℕ) : ℝ :=
  ∑ p ∈ P, ∑ j ∈ Finset.Ico 2 (k+2), ((n / p^j : ℕ) : ℝ) * Real.log (p:ℝ)

def primePowerSelectedMass (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ p ∈ P, ∑ j ∈ Finset.Ico 2 (k+2), Real.log (p:ℝ) / (p:ℝ)^j

def primePowerSelectedCost (P : Finset ℕ) (k : ℕ) : ℝ :=
  (k:ℝ) * ∑ p ∈ P, Real.log (p:ℝ)

theorem prime_factorial_selected_powers {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    n / p + ∑ j ∈ Finset.Ico 2 (k+2), n / p^j ≤ (n.factorial).factorization p := by
  have hsum : (∑ j ∈ Finset.Ico 1 (k+2), n / p^j) ≤ (n.factorial).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp
    apply (hp.pow_dvd_factorial_iff (b := max (k+2) (Nat.log p n+2)) (by omega)).mpr
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_Ico] at hj ⊢
      exact ⟨hj.1, lt_of_lt_of_le hj.2 (le_max_left _ _)⟩
    · intros; exact Nat.zero_le _
  have he : (∑ j ∈ Finset.Ico 1 (k+2), n / p^j) =
      n / p + ∑ j ∈ Finset.Ico 2 (k+2), n / p^j := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k+2)]
    simp
  rwa [he] at hsum

theorem primePowerFloorCredit_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (k n : ℕ) :
    0 ≤ primePowerFloorCredit P k n := by
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le))

set_option maxHeartbeats 3200000 in
/-- The exact floor credit is subtracted before applying Stirling. -/
theorem prime_floor_log_sum_add_credit_le_factorial {P : Finset ℕ} {n : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n) (k : ℕ) :
    (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, ((n/p:ℕ):ℝ)*Real.log (p:ℝ)) +
      primePowerFloorCredit P k n ≤ Real.log (n.factorial:ℝ) := by
  classical
  let A := (Finset.range (n+1)).filter Nat.Prime
  have hPA : P ⊆ A := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (hP p hp).2; omega), (hP p hp).1⟩
  have hsub : primePowerFloorCredit P k n ≤
      ∑ p ∈ A, ∑ j ∈ Finset.Ico 2 (k+2), ((n / p^j : ℕ):ℝ)*Real.log (p:ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hPA
    intro p hp _
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, factorial_prime_support]
  calc
    _ ≤ (∑ p ∈ A, ((n/p:ℕ):ℝ)*Real.log (p:ℝ)) +
        ∑ p ∈ A, ∑ j ∈ Finset.Ico 2 (k+2), ((n / p^j : ℕ):ℝ)*Real.log (p:ℝ) := add_le_add le_rfl hsub
    _ = ∑ p ∈ A, (((n/p:ℕ):ℝ) + ∑ j ∈ Finset.Ico 2 (k+2), ((n / p^j : ℕ):ℝ))*Real.log (p:ℝ) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))
      exact_mod_cast prime_factorial_selected_powers hp' n k

/-- Retaining any selected higher prime powers improves the old upper bound. -/
theorem prime_weighted_sum_upper_floor_credit {P : Finset ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n) (k : ℕ) :
    (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ)+Real.log 4-1+(Real.log (n:ℝ)+1)/(n:ℝ)-primePowerFloorCredit P k n/(n:ℝ) := by
  have hpoint : ∀ p∈(Finset.range (n+1)).filter Nat.Prime,
      (n:ℝ)*(Real.log (p:ℝ)/(p:ℝ)) ≤ ((n/p:ℕ):ℝ)*Real.log (p:ℝ)+Real.log (p:ℝ) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hdiv : (n:ℝ)/(p:ℝ) ≤ ((n/p:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ (by exact_mod_cast hp'.pos : (0:ℝ) < p)).mpr
      have hr := Nat.mod_lt n hp'.pos
      have hd := Nat.div_add_mod n p
      have hh : n ≤ (n/p+1)*p := by nlinarith
      exact_mod_cast hh
    have h := mul_le_mul_of_nonneg_right hdiv
      (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp'.one_lt.le))
    convert h using 1 <;> ring
  have hs := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  have hf := (prime_floor_log_sum_add_credit_le_factorial hP k).trans (log_factorial_upper n hn)
  have ht := primeThetaNat_le n
  change (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)) ≤ (n:ℝ)*Real.log 4 at ht
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (n:ℝ)*((Real.log (n:ℝ)+1)/(n:ℝ))=Real.log (n:ℝ)+1 := by field_simp
  have hc : (n:ℝ)*(primePowerFloorCredit P k n/(n:ℝ))=primePowerFloorCredit P k n := by field_simp
  apply (mul_le_mul_iff_right₀ hn0).mp
  nlinarith

/-- A finite geometric mass lower-bounds the floor credit, with explicit rounding cost. -/
theorem primePowerSelectedMass_le_floor_add_cost {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (k n : ℕ) :
    (n:ℝ)*primePowerSelectedMass P k ≤ primePowerFloorCredit P k n+primePowerSelectedCost P k := by
  have hpoint : ∀ p ∈ P, ∀ j ∈ Finset.Ico 2 (k+2),
      (n:ℝ)*(Real.log (p:ℝ)/(p:ℝ)^j) ≤ ((n/p^j:ℕ):ℝ)*Real.log (p:ℝ)+Real.log (p:ℝ) := by
    intro p hp j hj
    have hdiv : (n:ℝ)/((p^j:ℕ):ℝ) ≤ ((n/p^j:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ (by exact_mod_cast pow_pos (hP p hp).pos j : (0:ℝ) < (p^j:ℕ))).mpr
      have hr := Nat.mod_lt n (pow_pos (hP p hp).pos j)
      have hd := Nat.div_add_mod n (p^j)
      have hh : n ≤ (n/p^j+1)*p^j := by nlinarith
      exact_mod_cast hh
    rw [Nat.cast_pow] at hdiv
    have h := mul_le_mul_of_nonneg_right hdiv
      (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (hP p hp).one_lt.le))
    convert h using 1 <;> ring
  have hs := Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (hpoint p hp))
  simpa [primePowerSelectedMass, primePowerFloorCredit, primePowerSelectedCost,
    Finset.mul_sum, Finset.sum_add_distrib, Nat.card_Ico, mul_comm] using hs

/-- A completely elementary upper bound with an explicit selected prime-power saving. -/
theorem prime_weighted_sum_upper_selected {P : Finset ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n) (k : ℕ) :
    (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ)+Real.log 4-1-primePowerSelectedMass P k+
        (Real.log (n:ℝ)+1+primePowerSelectedCost P k)/(n:ℝ) := by
  have hu := prime_weighted_sum_upper_floor_credit hn hP k
  have hc := primePowerSelectedMass_le_floor_add_cost (fun p hp => (hP p hp).1) k n
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (n:ℝ)*((Real.log (n:ℝ)+1)/(n:ℝ))=Real.log (n:ℝ)+1 := by field_simp
  have he' : (n:ℝ)*((Real.log (n:ℝ)+1+primePowerSelectedCost P k)/(n:ℝ))=
      Real.log (n:ℝ)+1+primePowerSelectedCost P k := by field_simp
  have he'' : (n:ℝ)*(primePowerFloorCredit P k n/(n:ℝ))=primePowerFloorCredit P k n := by field_simp
  apply hu.trans
  apply (mul_le_mul_iff_right₀ hn0).mp
  nlinarith
end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.PrimePowerUpperCertificateV215
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace JacobsthalFormal

/-- The selected primes and exponents are only a convenience; the preceding theorem
allows any finite selection and never discards the exact floor saving. -/
def primePowerUpperPrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}

theorem primePowerUpperPrimes_valid : ∀ p ∈ primePowerUpperPrimes, p.Prime ∧ p ≤ 47 := by
  decide +kernel

noncomputable section

def primePowerLogLower (p : ℕ) : ℚ :=
  if p=2 then 693147/1000000 else
  if p=3 then 1098612/1000000 else
  if p=5 then 1609437/1000000 else
  if p=7 then 1945910/1000000 else
  if p=11 then 2397895/1000000 else
  if p=13 then 2564949/1000000 else
  if p=17 then 2833213/1000000 else
  if p=19 then 2944438/1000000 else
  if p=23 then 3135494/1000000 else
  if p=29 then 3367295/1000000 else
  if p=31 then 3433987/1000000 else
  if p=37 then 3610917/1000000 else
  if p=41 then 3713572/1000000 else
  if p=43 then 3761200/1000000 else
  if p=47 then 3850147/1000000 else
  0

theorem primePowerLogLower_le {p : ℕ} (hp : p ∈ primePowerUpperPrimes) :
    (primePowerLogLower p:ℝ) ≤ Real.log p := by
  simp only [primePowerUpperPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [primePowerLogLower] using primePowerUpperLog2_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog3_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog5_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog7_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog11_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog13_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog17_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog19_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog23_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog29_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog31_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog37_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog41_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog43_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog47_bounds.1

theorem primePowerUpperMass_lower : (7309/10000:ℝ) ≤ primePowerSelectedMass primePowerUpperPrimes 6 := by
  have hsum : (∑ p ∈ primePowerUpperPrimes, ∑ j ∈ Finset.Ico 2 (6+2),
      (primePowerLogLower p:ℝ)/(p:ℝ)^j) ≤ primePowerSelectedMass primePowerUpperPrimes 6 := by
    apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro j hj
    exact div_le_div_of_nonneg_right (primePowerLogLower_le hp) (by positivity)
  have hq : (7309/10000:ℚ) ≤ ∑ p ∈ primePowerUpperPrimes, ∑ j ∈ Finset.Ico 2 (6+2),
      primePowerLogLower p/(p:ℚ)^j := by decide +kernel
  have hr : (7309/10000:ℝ) ≤ ∑ p ∈ primePowerUpperPrimes, ∑ j ∈ Finset.Ico 2 (6+2),
      (primePowerLogLower p:ℝ)/(p:ℝ)^j := by
    have hh := (Rat.cast_le (K := ℝ)).2 hq
    simpa only [Rat.cast_div, Rat.cast_sum, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hh
  exact hr.trans hsum

theorem primePowerLogUpper_ge {p : ℕ} (hp : p ∈ primePowerUpperPrimes) :
    Real.log p ≤ ((primePowerLogLower p+1/1000000:ℚ):ℝ) := by
  simp only [primePowerUpperPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := primePowerUpperLog2_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog3_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog5_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog7_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog11_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog13_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog17_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog19_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog23_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog29_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog31_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog37_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog41_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog43_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog47_bounds.2
    norm_num [primePowerLogLower] at *
    exact h

theorem primePowerUpperCost_upper : primePowerSelectedCost primePowerUpperPrimes 6 ≤ 246 := by
  have hs := Finset.sum_le_sum (fun p (hp : p ∈ primePowerUpperPrimes) => primePowerLogUpper_ge hp)
  have hm := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 6)
  have hq : (6:ℚ)*(∑ p ∈ primePowerUpperPrimes, (primePowerLogLower p+1/1000000)) ≤ 246 := by decide +kernel
  have hr : (6:ℝ)*(∑ p ∈ primePowerUpperPrimes, ((primePowerLogLower p+1/1000000:ℚ):ℝ)) ≤ 246 := by
    have hh := (Rat.cast_le (K := ℝ)).2 hq
    simpa only [Rat.cast_mul, Rat.cast_sum, Rat.cast_ofNat, Rat.cast_add, Rat.cast_div, Rat.cast_one] using hh
  exact hm.trans hr

theorem primePowerUpper_log4 : Real.log 4 ≤ (13863/10000:ℝ) := by
  have h := primePowerUpperLog4_bounds.2
  linarith

theorem primePowerUpper_log36288 : Real.log 36288 ≤ (21/2:ℝ) := by
  have h := primePowerUpperLog36288_bounds.2
  linarith

/-- Global, unconditional weighted-prime improvement beyond the certified harmonic horizon. -/
theorem prime_weighted_sum_upper_tail {n : ℕ} (hn : 36288 ≤ n) :
    (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ) - 337/1000 := by
  have hP : ∀ p ∈ primePowerUpperPrimes, p.Prime ∧ p ≤ n := by
    intro p hp
    have h := primePowerUpperPrimes_valid p hp
    exact ⟨h.1, by omega⟩
  have hu := prime_weighted_sum_upper_selected (by omega : 1 ≤ n) hP 6
  have hnR : (36288:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have he := prime_weighted_endpoint_antitone (by norm_num : (1:ℝ) ≤ 36288) hnR
  have he' : (Real.log (n:ℝ)+1)/(n:ℝ) ≤ (23/2:ℝ)/36288 := by
    exact he.trans (div_le_div_of_nonneg_right (by have := primePowerUpper_log36288; linarith) (by norm_num))
  have hc : primePowerSelectedCost primePowerUpperPrimes 6/(n:ℝ) ≤ (246:ℝ)/36288 := by
    calc
      _ ≤ 246/(n:ℝ) := div_le_div_of_nonneg_right primePowerUpperCost_upper hn0.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
  have hm := primePowerUpperMass_lower
  have hl := primePowerUpper_log4
  rw [add_div] at hu
  linarith

theorem prime_weighted_sum_upper_sub_third {n : ℕ} (hn : 36288 ≤ n) :
    (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ) - 1/3 := by
  have h := prime_weighted_sum_upper_tail hn
  linarith
end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.PrimeThirtyTailV215
set_option autoImplicit false
namespace JacobsthalFormal
noncomputable section

def primeThirtyError (x : ℝ) : ℝ := (2*(Real.log x+1)^2+35)/x

theorem primeThirtyError_hasDeriv {x : ℝ} (hx : 0<x) :
    HasDerivAt primeThirtyError ((-2*(Real.log x)^2-33)/x^2) x := by
  have h := (((((Real.hasDerivAt_log hx.ne').add_const 1).pow 2).const_mul 2).add_const 35).div (hasDerivAt_id x) hx.ne'
  convert h using 1
  · funext y
    rfl
  · simp only [id_eq, Pi.pow_apply]
    field_simp [hx.ne'] <;> ring

theorem primeThirtyError_antitone {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    primeThirtyError b≤primeThirtyError a := by
  have hm : AntitoneOn primeThirtyError (Set.Ioi (0:ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    · intro x hx
      exact (primeThirtyError_hasDeriv hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (primeThirtyError_hasDeriv (Set.mem_of_mem_of_subset hx interior_subset)).hasDerivWithinAt
    · intro x hx
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (Real.log x)]) (sq_nonneg x)
  exact hm ha (ha.trans_le hab) hab

theorem primeThirtyError_horizon {x : ℝ} (hx : 36288≤x) :
    primeThirtyError x≤(599/72576:ℝ) := by
  apply (primeThirtyError_antitone (by norm_num : (0:ℝ)<36288) hx).trans
  have hL := primePowerUpper_log36288
  have hL0 := Real.log_nonneg (by norm_num : (1:ℝ)≤36288)
  unfold primeThirtyError
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<36288)).mpr
  nlinarith

theorem primePsiNat_thirty_tail {n : ℕ} (hn : 36288≤n) :
    primePsiNat n≤(557/500:ℝ)*n := by
  have h := primePsiNat_thirty_upper n
  have hC := primeThirtyConstant_bounds.2
  have hnR : (36288:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hE := primeThirtyError_horizon hnR
  unfold primeThirtyError at hE
  have hE' := (div_le_iff₀ hn0).mp hE
  have hC' := mul_le_mul_of_nonneg_right hC hn0.le
  nlinarith

theorem primeThetaNat_thirty_tail {n : ℕ} (hn : 36288≤n) :
    primeThetaNat n≤(557/500:ℝ)*n :=
  (primeThetaNat_le_primePsiNat n).trans (primePsiNat_thirty_tail hn)

theorem primeThetaNat_thirty_choice (n : ℕ) :
    primeThetaNat n≤min ((n:ℝ)*Real.log 4)
      ((6/5)*primeThirtyConstant*n+2*(Real.log (n:ℝ)+1)^2+35) :=
  le_min (primeThetaNat_le n) (primeThetaNat_thirty_upper n)

end
end JacobsthalFormal

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.PrimePowerSeparationV216

set_option autoImplicit false
namespace JacobsthalFormal.PrimePowerSeparation
open scoped BigOperators
noncomputable section

/-- Standalone prime sum, connected definitionally to `primeThetaNat` by the bridge module. -/
def theta (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ)

/-- Standalone prime-power sum, with the same endpoints as `primePsiNat`. -/
def psi (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (n+1), ArithmeticFunction.vonMangoldt d

/-- The finite set of prime bases and positive exponents below an integer endpoint. -/
def powers (n : ℕ) : Finset (Σ _p : ℕ, ℕ) :=
  ((Finset.range (n+1)).filter Nat.Prime).sigma fun p => Finset.range (Nat.log p n)

/-- Exact reindexing by the unique prime base and exponent; no prime powers are discarded. -/
theorem psi_eq_prime_logs (n : ℕ) :
    psi n = ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime,
      (Nat.log p n : ℝ)*Real.log (p:ℝ) := by
  classical
  have he : (∑ a ∈ powers n, ArithmeticFunction.vonMangoldt (a.1^(a.2+1))) =
      ∑ d ∈ (Finset.range (n+1)).filter IsPrimePow, ArithmeticFunction.vonMangoldt d := by
    apply Finset.sum_bij (fun a _ => a.1^(a.2+1))
    · intro a ha
      obtain ⟨hp,hk⟩ := Finset.mem_sigma.mp ha
      obtain ⟨hpn,hp⟩ := Finset.mem_filter.mp hp
      have hk' : a.2+1 ≤ Nat.log a.1 n := by have := Finset.mem_range.mp hk; omega
      have hle := Nat.pow_le_of_le_log (by have := Finset.mem_range.mp hpn; have := hp.two_le; omega : n≠0) hk'
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp.isPrimePow.pow (by omega)⟩
    · intro a ha b hb hab
      have hpa := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).1).2
      have hpb := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).1).2
      obtain ⟨hp,hk⟩ := hpa.pow_inj hpb hab
      cases a
      cases b
      simp_all
    · intro d hd
      obtain ⟨hdn,hd⟩ := Finset.mem_filter.mp hd
      obtain ⟨p,k,hp,hk,hpow⟩ := (isPrimePow_nat_iff d).mp hd
      have hdn' : d≤n := by have := Finset.mem_range.mp hdn; omega
      have hkle : k≤Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (hpow ▸ hdn')
      have hpn : p≤n := by
        calc
          p=p^1 := by simp
          _≤p^k := Nat.pow_le_pow_right hp.one_lt.le hk
          _≤n := hpow ▸ hdn'
      refine ⟨⟨p,k-1⟩,?_,?_⟩
      · apply Finset.mem_sigma.mpr
        dsimp only
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩,
          Finset.mem_range.mpr (by omega)⟩
      · simpa [Nat.sub_add_cancel hk] using hpow
    · intro a ha
      rfl
  have hfilter : (∑ d ∈ (Finset.range (n+1)).filter IsPrimePow, ArithmeticFunction.vonMangoldt d)=psi n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
    intro h
    exact hnot (Finset.mem_filter.mpr ⟨hd,h⟩)
  rw [hfilter] at he
  rw [← he]
  unfold powers
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  simp [ArithmeticFunction.vonMangoldt_apply_pow, ArithmeticFunction.vonMangoldt_apply_prime hp']

/-- Higher powers have bases at most the integer square root. -/
theorem psi_sub_theta (n : ℕ) :
    psi n-theta n = ∑ p ∈ (Finset.range (Nat.sqrt n+1)).filter Nat.Prime,
      ((Nat.log p n-1 : ℕ):ℝ)*Real.log (p:ℝ) := by
  classical
  rw [psi_eq_prime_logs,theta,← Finset.sum_sub_distrib]
  have hpoint : ∀ p ∈ (Finset.range (n+1)).filter Nat.Prime,
      (Nat.log p n:ℝ)*Real.log (p:ℝ)-Real.log (p:ℝ)=
        ((Nat.log p n-1:ℕ):ℝ)*Real.log (p:ℝ) := by
    intro p hp
    have hpn : p≤n := by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
    have hp' := (Finset.mem_filter.mp hp).2
    have hk : 1≤Nat.log p n := Nat.le_log_of_pow_le hp'.one_lt (by simpa using hpn)
    rw [Nat.cast_sub hk,Nat.cast_one]
    ring
  simp_rw [Finset.sum_congr rfl hpoint]
  symm
  apply Finset.sum_subset
  · intro p hp
    obtain ⟨hp,hprime⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; have := Nat.sqrt_le_self n; omega),hprime⟩
  · intro p hp hsmall
    have hp' := (Finset.mem_filter.mp hp).2
    have hnot : ¬p≤Nat.sqrt n := by
      intro h
      exact hsmall (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp'⟩)
    have hnp : n<p^2 := by simpa only [Nat.le_sqrt',not_le] using hnot
    have hlog : Nat.log p n<2 := Nat.log_lt_of_lt_pow
      (by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; have := hp'.two_le; omega) hnp
    have hz : Nat.log p n-1=0 := by omega
    simp [hz]

/-- Every prime base contributes at most one full logarithmic endpoint. -/
theorem prime_log_multiplicity_le {n p : ℕ} (hn : 1≤n) (hp : p.Prime) :
    (Nat.log p n:ℝ)*Real.log (p:ℝ) ≤ Real.log (n:ℝ) := by
  have hpR : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hpow := Nat.pow_log_le_self p (by omega : n≠0)
  have h := Real.log_le_log (by positivity : (0:ℝ)<(p:ℝ)^(Nat.log p n))
    (show (p:ℝ)^(Nat.log p n)≤(n:ℝ) by exact_mod_cast hpow)
  simpa only [Real.log_pow] using h

/-- The correction retains the actual count of prime bases up to sqrt(n). -/
theorem psi_sub_theta_le_prime_count {n : ℕ} (hn : 1≤n) :
    psi n-theta n ≤
      (((Finset.range (Nat.sqrt n+1)).filter Nat.Prime).card:ℝ)*Real.log (n:ℝ) := by
  rw [psi_sub_theta]
  calc
    _≤∑ _p ∈ (Finset.range (Nat.sqrt n+1)).filter Nat.Prime, Real.log (n:ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have h := prime_log_multiplicity_le hn hp'
      have hc : ((Nat.log p n-1:ℕ):ℝ)≤(Nat.log p n:ℝ) := by exact_mod_cast Nat.sub_le (Nat.log p n) 1
      exact (mul_le_mul_of_nonneg_right hc (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))).trans h
    _=_ := by simp

/-- The six-wheel count is valid at every endpoint; the three small primes are retained. -/
theorem prime_count_six_wheel (m : ℕ) :
    (((Finset.range (m+1)).filter Nat.Prime).card:ℝ) ≤ (m:ℝ)/3+3 := by
  have he : ((Finset.range (m+1)).filter Nat.Prime).card=Nat.primeCounting' (m+1) := by
    rw [Nat.primeCounting',Nat.count_eq_card_filter_range]
  rw [he]
  by_cases hm : m<6
  · have h := Nat.monotone_primeCounting' (show m+1≤6 by omega)
    have h6 : Nat.primeCounting' 6=3 := by decide +kernel
    rw [h6] at h
    have hr : (Nat.primeCounting' (m+1):ℝ)≤3 := by exact_mod_cast h
    have hmR : (0:ℝ)≤m := by positivity
    linarith
  · have h := Nat.primeCounting'_add_le (a := 6) (k := 7) (by decide) (by decide) (m-6)
    have he' : 7+(m-6)=m+1 := by omega
    rw [he'] at h
    have h7 : Nat.primeCounting' 7=3 := by decide +kernel
    have h6 : Nat.totient 6=2 := by decide +kernel
    rw [h7,h6] at h
    have hd : 6*((m-6)/6)≤m-6 := Nat.mul_div_le (m-6) 6
    have hn : 3*Nat.primeCounting' (m+1)≤m+9 := by omega
    have hr : 3*(Nat.primeCounting' (m+1):ℝ)≤(m:ℝ)+9 := by exact_mod_cast hn
    linarith

/-- Explicit correction using the prime count on the six-wheel, rather than all integers. -/
theorem psi_sub_theta_le_sqrt {n : ℕ} (hn : 1≤n) :
    psi n-theta n ≤ (Real.sqrt (n:ℝ)/3+3)*Real.log (n:ℝ) := by
  have h := psi_sub_theta_le_prime_count hn
  have hc := prime_count_six_wheel (Nat.sqrt n)
  have hs : (Nat.sqrt n:ℝ)≤Real.sqrt (n:ℝ) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.sqrt_le' n
  have hL : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  exact h.trans (mul_le_mul_of_nonneg_right (hc.trans (by linarith)) hL)

end
end JacobsthalFormal.PrimePowerSeparation

end

section
-- Source: CrowdSharp mertens-tail-sharp / JacobsthalFormal.PrimeThetaLowerV216

set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- A more precise rational lower bound for the existing factorial constant. -/
theorem primeThirtyConstant_lower_921 : (921/1000:ℝ)≤primeThirtyConstant := by
  unfold primeThirtyConstant
  rw [primeThirty_log30]
  have h2 := primePowerUpperLog2_bounds
  have h3 := primePowerUpperLog3_bounds
  have h5 := primePowerUpperLog5_bounds
  linarith

/-- Exact higher-prime-power separation for the existing Chebyshev functions. -/
theorem primePsiNat_sub_theta_exact (n : ℕ) :
    primePsiNat n-primeThetaNat n =
      ∑ p ∈ (Finset.range (Nat.sqrt n+1)).filter Nat.Prime,
        ((Nat.log p n-1:ℕ):ℝ)*Real.log (p:ℝ) :=
  PrimePowerSeparation.psi_sub_theta n

/-- A fully elementary prime-power correction with six-wheel counting. -/
theorem primePsiNat_sub_theta_sqrt {n : ℕ} (hn : 1≤n) :
    primePsiNat n-primeThetaNat n≤(Real.sqrt (n:ℝ)/3+3)*Real.log (n:ℝ) :=
  PrimePowerSeparation.psi_sub_theta_le_sqrt hn

/-- Retain the factorial constant and the complete variable correction. -/
theorem primeThetaNat_thirty_lower_explicit {n : ℕ} (hn : 30≤n) :
    primeThirtyConstant*n-1-(Real.sqrt (n:ℝ)/3+8)*Real.log (n:ℝ)≤primeThetaNat n := by
  have hpsi := primePsiNat_thirty_lower hn
  have hsep := primePsiNat_sub_theta_sqrt (by omega : 1≤n)
  nlinarith

theorem prime_log_horizon_ge_two : (2:ℝ)≤Real.log 36288 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<36) (by norm_num : (36:ℝ)≤36288)
  have he : Real.log (36:ℝ)=2*Real.log 6 := by
    rw [show (36:ℝ)=6^2 by norm_num,Real.log_pow]
    norm_num
  rw [he] at h
  have h6 := primeThirty_log6_lower
  linarith

/-- The square-root term is bounded at the first unproved kernel endpoint. -/
theorem prime_log_div_sqrt_horizon {x : ℝ} (hx : 36288≤x) :
    Real.log x/Real.sqrt x≤(21/380:ℝ) := by
  have ha : Real.exp 2≤(36288:ℝ) :=
    (Real.le_log_iff_exp_le (by norm_num)).mp prime_log_horizon_ge_two
  have h := Real.log_div_sqrt_antitoneOn ha (ha.trans hx) hx
  have hs : (190:ℝ)≤Real.sqrt (36288:ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  have h0 : (0:ℝ)<Real.sqrt (36288:ℝ) := by positivity
  apply h.trans
  apply (div_le_iff₀ h0).mpr
  have hL := primePowerUpper_log36288
  nlinarith

/-- A two-sided Chebyshev estimate on the entire infinite tail, independent of the PNT. -/
theorem primeThetaNat_thirty_lower {n : ℕ} (hn : 36288≤n) :
    (9/10:ℝ)*n≤primeThetaNat n := by
  have hnR : (36288:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hs0 : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn0
  have hlog := prime_log_div_sqrt_horizon hnR
  have hL := (div_le_iff₀ hs0).mp hlog
  have hprod := mul_le_mul_of_nonneg_right hL hs0.le
  have hsquare := Real.sq_sqrt hn0.le
  have he := prime_weighted_endpoint_antitone (by norm_num : (1:ℝ)≤36288) hnR
  have hL0 : 0≤Real.log (n:ℝ) := Real.log_nonneg (by linarith)
  have hlogH := primePowerUpper_log36288
  have he' : (Real.log (n:ℝ)+1)/(n:ℝ)≤(23/2:ℝ)/36288 :=
    he.trans (div_le_div_of_nonneg_right (by linarith) (by norm_num))
  have he'' := (div_le_iff₀ hn0).mp he'
  have hlower := primeThetaNat_thirty_lower_explicit (by omega : 30≤n)
  have hc := mul_le_mul_of_nonneg_right primeThirtyConstant_lower_921 hn0.le
  nlinarith

/-- Natural-input sandwich with explicit constants. -/
theorem primeThetaNat_thirty_sandwich {n : ℕ} (hn : 36288≤n) :
    (9/10:ℝ)*n≤primeThetaNat n ∧ primeThetaNat n≤(557/500:ℝ)*n :=
  ⟨primeThetaNat_thirty_lower hn,primeThetaNat_thirty_tail hn⟩

end
end JacobsthalFormal

end


open scoped Classical
open JacobsthalFormal

namespace SharpBounds

private def dividesTest (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 36288) &&
    (List.range 190).all (fun j => decide (p < (j+2)^2 ∨ p % (j+2) ≠ 0))

private theorem test_of_prime {p : ℕ} (hp : p.Prime) (hb : p < 36288) :
    dividesTest p = true := by
  simp only [dividesTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hp.two_le, hb⟩, ?_⟩
  intro j hj
  by_cases h : p < (j+2)^2
  · exact Or.inl h
  · refine Or.inr fun hz => ?_
    have hd := Nat.dvd_of_mod_eq_zero hz
    rcases (Nat.dvd_prime hp).mp hd with he | he
    · omega
    · rw [he] at h
      nlinarith [hp.two_le]

private def upperCredit (p : ℕ) : ℕ := if dividesTest p then (p ^ 256).log2 + 1 else 0

private theorem credit_upper {p : ℕ} (hp : p < 36288) :
    256 * (if p.Prime then Real.log (p : ℝ) else 0) ≤
      (upperCredit p : ℝ) * (693147181 / 1000000000) := by
  by_cases h : p.Prime
  · simp only [if_pos h, upperCredit, test_of_prime h hp, Bool.true_eq]
    simpa using crowdsharp_rounded_dyadic_log_upper p 256 h.pos (693147181 / 1000000000)
      (by linarith [Real.log_two_lt_d9])
  · simp only [if_neg h, mul_zero]
    positivity

private def totalUpper (n : ℕ) : ℕ := ∑ p ∈ Finset.range (n + 1), upperCredit p

private theorem total_upper {n : ℕ} (hn : n < 36288) :
    256 * primeThetaNat n ≤ (totalUpper n : ℝ) * (693147181 / 1000000000) := by
  simp only [totalUpper, Nat.cast_sum, Finset.sum_mul, primeThetaNat, Finset.sum_filter,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp => credit_upper (by have := Finset.mem_range.mp hp; omega)

private def validAt (n z : ℕ) : Bool :=
  decide (693147181 * z * 500 ≤ 557 * n * 256 * 1000000000)

private def scan (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, z, last => decide (z ≤ last)
  | k+1, z, last => validAt n z && scan (n+1) k (z + upperCredit (n+1)) last

private def segment (n k a b : ℕ) : Prop :=
  totalUpper n ≤ a → totalUpper (n+k) ≤ b ∧
    ∀ i, n ≤ i → i < n+k → validAt i (totalUpper i) = true

private theorem scan_sound {n k a b : ℕ} (h : scan n k a b = true) : segment n k a b := by
  induction k generalizing n a with
  | zero =>
    intro ha
    exact ⟨ha.trans (of_decide_eq_true h), fun i hi he => by omega⟩
  | succ k ih =>
    simp only [scan, Bool.and_eq_true] at h
    intro ha
    have hn : totalUpper (n+1) = totalUpper n + upperCredit (n+1) := Finset.sum_range_succ ..
    obtain ⟨hfinal, hcells⟩ := ih h.2 (hn ▸ Nat.add_le_add_right ha _)
    refine ⟨by simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hfinal, ?_⟩
    intro i hi he
    rcases hi.eq_or_lt with rfl | hi
    · simp only [validAt, decide_eq_true_eq] at h ⊢
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)).trans h.1
    · exact hcells i (by omega) (by omega)

private theorem join {n k l a b c : ℕ} (h : segment n k a b)
    (t : segment (n+k) l b c) : segment n (k+l) a c := by
  intro ha
  obtain ⟨hb, hs⟩ := h ha
  obtain ⟨hc, ht⟩ := t hb
  refine ⟨by simpa only [Nat.add_assoc] using hc, ?_⟩
  intro i hi he
  by_cases hm : i < n+k
  · exact hs i hi hm
  · exact ht i (by omega) (by omega)

private theorem block0 : segment 0 256 0 85755 :=
  scan_sound (by decide +kernel)
private theorem block1 : segment 256 256 85755 179916 :=
  scan_sound (by decide +kernel)
private theorem block2 : segment 512 256 179916 270586 :=
  scan_sound (by decide +kernel)
private theorem block3 : segment 768 256 270586 363487 :=
  scan_sound (by decide +kernel)
private theorem block4 : segment 1024 256 363487 454549 :=
  scan_sound (by decide +kernel)
private theorem block5 : segment 1280 256 454549 548258 :=
  scan_sound (by decide +kernel)
private theorem block6 : segment 1536 256 548258 646856 :=
  scan_sound (by decide +kernel)
private theorem block7 : segment 1792 256 646856 733469 :=
  scan_sound (by decide +kernel)
private theorem block8 : segment 2048 256 733469 827139 :=
  scan_sound (by decide +kernel)
private theorem block9 : segment 2304 256 827139 922153 :=
  scan_sound (by decide +kernel)
private theorem block10 : segment 2560 256 922153 1021375 :=
  scan_sound (by decide +kernel)
private theorem block11 : segment 2816 256 1021375 1109883 :=
  scan_sound (by decide +kernel)
private theorem block12 : segment 3072 256 1109883 1196364 :=
  scan_sound (by decide +kernel)
private theorem block13 : segment 3328 256 1196364 1298711 :=
  scan_sound (by decide +kernel)
private theorem block14 : segment 3584 256 1298711 1389791 :=
  scan_sound (by decide +kernel)
private theorem block15 : segment 3840 256 1389791 1487727 :=
  scan_sound (by decide +kernel)
private theorem block16 : segment 4096 256 1487727 1580241 :=
  scan_sound (by decide +kernel)
private theorem block17 : segment 4352 256 1580241 1670313 :=
  scan_sound (by decide +kernel)
private theorem block18 : segment 4608 256 1670313 1757826 :=
  scan_sound (by decide +kernel)
private theorem block19 : segment 4864 256 1757826 1864788 :=
  scan_sound (by decide +kernel)
private theorem block20 : segment 5120 256 1864788 1937558 :=
  scan_sound (by decide +kernel)
private theorem block21 : segment 5376 256 1937558 2036146 :=
  scan_sound (by decide +kernel)
private theorem block22 : segment 5632 256 2036146 2151290 :=
  scan_sound (by decide +kernel)
private theorem block23 : segment 5888 256 2151290 2234894 :=
  scan_sound (by decide +kernel)
private theorem block24 : segment 6144 256 2234894 2341503 :=
  scan_sound (by decide +kernel)
private theorem block25 : segment 6400 256 2341503 2416143 :=
  scan_sound (by decide +kernel)
private theorem block26 : segment 6656 256 2416143 2520423 :=
  scan_sound (by decide +kernel)
private theorem block27 : segment 6912 256 2520423 2608769 :=
  scan_sound (by decide +kernel)
private theorem block28 : segment 7168 256 2608769 2690893 :=
  scan_sound (by decide +kernel)
private theorem block29 : segment 7424 256 2690893 2796440 :=
  scan_sound (by decide +kernel)
private theorem block30 : segment 7680 256 2796440 2892447 :=
  scan_sound (by decide +kernel)
private theorem block31 : segment 7936 256 2892447 2978843 :=
  scan_sound (by decide +kernel)
private theorem block32 : segment 8192 256 2978843 3075540 :=
  scan_sound (by decide +kernel)
private theorem block33 : segment 8448 256 3075540 3165887 :=
  scan_sound (by decide +kernel)
private theorem block34 : segment 8704 256 3165887 3263205 :=
  scan_sound (by decide +kernel)
private theorem block35 : segment 8960 256 3263205 3360843 :=
  scan_sound (by decide +kernel)
private theorem block36 : segment 9216 256 3360843 3465545 :=
  scan_sound (by decide +kernel)
private theorem block37 : segment 9472 256 3465545 3553608 :=
  scan_sound (by decide +kernel)
private theorem block38 : segment 9728 256 3553608 3655502 :=
  scan_sound (by decide +kernel)
private theorem block39 : segment 9984 256 3655502 3740663 :=
  scan_sound (by decide +kernel)
private theorem block40 : segment 10240 256 3740663 3839701 :=
  scan_sound (by decide +kernel)
private theorem block41 : segment 10496 256 3839701 3932167 :=
  scan_sound (by decide +kernel)
private theorem block42 : segment 10752 256 3932167 4021439 :=
  scan_sound (by decide +kernel)
private theorem block43 : segment 11008 256 4021439 4110932 :=
  scan_sound (by decide +kernel)
private theorem block44 : segment 11264 256 4110932 4204095 :=
  scan_sound (by decide +kernel)
private theorem block45 : segment 11520 256 4204095 4273263 :=
  scan_sound (by decide +kernel)
private theorem block46 : segment 11776 256 4273263 4380711 :=
  scan_sound (by decide +kernel)
private theorem block47 : segment 12032 256 4380711 4481469 :=
  scan_sound (by decide +kernel)
private theorem block48 : segment 12288 256 4481469 4582460 :=
  scan_sound (by decide +kernel)
private theorem block49 : segment 12544 256 4582460 4680167 :=
  scan_sound (by decide +kernel)
private theorem block50 : segment 12800 256 4680167 4781587 :=
  scan_sound (by decide +kernel)
private theorem block51 : segment 13056 256 4781587 4869194 :=
  scan_sound (by decide +kernel)
private theorem block52 : segment 13312 256 4869194 4956975 :=
  scan_sound (by decide +kernel)
private theorem block53 : segment 13568 256 4956975 5055488 :=
  scan_sound (by decide +kernel)
private theorem block54 : segment 13824 256 5055488 5147134 :=
  scan_sound (by decide +kernel)
private theorem block55 : segment 14080 256 5147134 5224835 :=
  scan_sound (by decide +kernel)
private theorem block56 : segment 14336 256 5224835 5323913 :=
  scan_sound (by decide +kernel)
private theorem block57 : segment 14592 256 5323913 5430265 :=
  scan_sound (by decide +kernel)
private theorem block58 : segment 14848 256 5430265 5519045 :=
  scan_sound (by decide +kernel)
private theorem block59 : segment 15104 256 5519045 5625777 :=
  scan_sound (by decide +kernel)
private theorem block60 : segment 15360 256 5625777 5718429 :=
  scan_sound (by decide +kernel)
private theorem block61 : segment 15616 256 5718429 5818371 :=
  scan_sound (by decide +kernel)
private theorem block62 : segment 15872 256 5818371 5922067 :=
  scan_sound (by decide +kernel)
private theorem block63 : segment 16128 256 5922067 6004448 :=
  scan_sound (by decide +kernel)
private theorem block64 : segment 16384 256 6004448 6090546 :=
  scan_sound (by decide +kernel)
private theorem block65 : segment 16640 256 6090546 6176774 :=
  scan_sound (by decide +kernel)
private theorem block66 : segment 16896 256 6176774 6273933 :=
  scan_sound (by decide +kernel)
private theorem block67 : segment 17152 256 6273933 6371250 :=
  scan_sound (by decide +kernel)
private theorem block68 : segment 17408 256 6371250 6468706 :=
  scan_sound (by decide +kernel)
private theorem block69 : segment 17664 256 6468706 6555465 :=
  scan_sound (by decide +kernel)
private theorem block70 : segment 17920 256 6555465 6660448 :=
  scan_sound (by decide +kernel)
private theorem block71 : segment 18176 256 6660448 6761955 :=
  scan_sound (by decide +kernel)
private theorem block72 : segment 18432 256 6761955 6845448 :=
  scan_sound (by decide +kernel)
private theorem block73 : segment 18688 256 6845448 6921790 :=
  scan_sound (by decide +kernel)
private theorem block74 : segment 18944 256 6921790 7001882 :=
  scan_sound (by decide +kernel)
private theorem block75 : segment 19200 256 7001882 7107604 :=
  scan_sound (by decide +kernel)
private theorem block76 : segment 19456 256 7107604 7202506 :=
  scan_sound (by decide +kernel)
private theorem block77 : segment 19712 256 7202506 7297541 :=
  scan_sound (by decide +kernel)
private theorem block78 : segment 19968 256 7297541 7403675 :=
  scan_sound (by decide +kernel)
private theorem block79 : segment 20224 256 7403675 7498955 :=
  scan_sound (by decide +kernel)
private theorem block80 : segment 20480 256 7498955 7579677 :=
  scan_sound (by decide +kernel)
private theorem block81 : segment 20736 256 7579677 7675194 :=
  scan_sound (by decide +kernel)
private theorem block82 : segment 20992 256 7675194 7778184 :=
  scan_sound (by decide +kernel)
private theorem block83 : segment 21248 256 7778184 7870261 :=
  scan_sound (by decide +kernel)
private theorem block84 : segment 21504 256 7870261 7973498 :=
  scan_sound (by decide +kernel)
private theorem block85 : segment 21760 256 7973498 8065783 :=
  scan_sound (by decide +kernel)
private theorem block86 : segment 22016 256 8065783 8165562 :=
  scan_sound (by decide +kernel)
private theorem block87 : segment 22272 256 8165562 8254355 :=
  scan_sound (by decide +kernel)
private theorem block88 : segment 22528 256 8254355 8361780 :=
  scan_sound (by decide +kernel)
private theorem block89 : segment 22784 256 8361780 8454496 :=
  scan_sound (by decide +kernel)
private theorem block90 : segment 23040 256 8454496 8551015 :=
  scan_sound (by decide +kernel)
private theorem block91 : segment 23296 256 8551015 8629060 :=
  scan_sound (by decide +kernel)
private theorem block92 : segment 23552 256 8629060 8736951 :=
  scan_sound (by decide +kernel)
private theorem block93 : segment 23808 256 8736951 8844961 :=
  scan_sound (by decide +kernel)
private theorem block94 : segment 24064 256 8844961 8938162 :=
  scan_sound (by decide +kernel)
private theorem block95 : segment 24320 256 8938162 9027739 :=
  scan_sound (by decide +kernel)
private theorem block96 : segment 24576 256 9027739 9102466 :=
  scan_sound (by decide +kernel)
private theorem block97 : segment 24832 256 9102466 9192221 :=
  scan_sound (by decide +kernel)
private theorem block98 : segment 25088 256 9192221 9289557 :=
  scan_sound (by decide +kernel)
private theorem block99 : segment 25344 256 9289557 9375746 :=
  scan_sound (by decide +kernel)
private theorem block100 : segment 25600 256 9375746 9477022 :=
  scan_sound (by decide +kernel)
private theorem block101 : segment 25856 256 9477022 9570891 :=
  scan_sound (by decide +kernel)
private theorem block102 : segment 26112 256 9570891 9668611 :=
  scan_sound (by decide +kernel)
private theorem block103 : segment 26368 256 9668611 9751370 :=
  scan_sound (by decide +kernel)
private theorem block104 : segment 26624 256 9751370 9864334 :=
  scan_sound (by decide +kernel)
private theorem block105 : segment 26880 256 9864334 9966097 :=
  scan_sound (by decide +kernel)
private theorem block106 : segment 27136 256 9966097 10034004 :=
  scan_sound (by decide +kernel)
private theorem block107 : segment 27392 256 10034004 10120850 :=
  scan_sound (by decide +kernel)
private theorem block108 : segment 27648 256 10120850 10230451 :=
  scan_sound (by decide +kernel)
private theorem block109 : segment 27904 256 10230451 10325020 :=
  scan_sound (by decide +kernel)
private theorem block110 : segment 28160 256 10325020 10408317 :=
  scan_sound (by decide +kernel)
private theorem block111 : segment 28416 256 10408317 10529589 :=
  scan_sound (by decide +kernel)
private theorem block112 : segment 28672 256 10529589 10624411 :=
  scan_sound (by decide +kernel)
private theorem block113 : segment 28928 256 10624411 10711727 :=
  scan_sound (by decide +kernel)
private theorem block114 : segment 29184 256 10711727 10814311 :=
  scan_sound (by decide +kernel)
private theorem block115 : segment 29440 256 10814311 10897969 :=
  scan_sound (by decide +kernel)
private theorem block116 : segment 29696 256 10897969 10977889 :=
  scan_sound (by decide +kernel)
private theorem block117 : segment 29952 256 10977889 11073115 :=
  scan_sound (by decide +kernel)
private theorem block118 : segment 30208 256 11073115 11153164 :=
  scan_sound (by decide +kernel)
private theorem block119 : segment 30464 256 11153164 11252359 :=
  scan_sound (by decide +kernel)
private theorem block120 : segment 30720 256 11252359 11343995 :=
  scan_sound (by decide +kernel)
private theorem block121 : segment 30976 256 11343995 11447172 :=
  scan_sound (by decide +kernel)
private theorem block122 : segment 31232 256 11447172 11535127 :=
  scan_sound (by decide +kernel)
private theorem block123 : segment 31488 256 11535127 11634638 :=
  scan_sound (by decide +kernel)
private theorem block124 : segment 31744 256 11634638 11703581 :=
  scan_sound (by decide +kernel)
private theorem block125 : segment 32000 256 11703581 11807075 :=
  scan_sound (by decide +kernel)
private theorem block126 : segment 32256 256 11807075 11922158 :=
  scan_sound (by decide +kernel)
private theorem block127 : segment 32512 256 11922158 12010453 :=
  scan_sound (by decide +kernel)
private theorem block128 : segment 32768 256 12010453 12118027 :=
  scan_sound (by decide +kernel)
private theorem block129 : segment 33024 256 12118027 12202607 :=
  scan_sound (by decide +kernel)
private theorem block130 : segment 33280 256 12202607 12310340 :=
  scan_sound (by decide +kernel)
private theorem block131 : segment 33536 256 12310340 12422003 :=
  scan_sound (by decide +kernel)
private theorem block132 : segment 33792 256 12422003 12510625 :=
  scan_sound (by decide +kernel)
private theorem block133 : segment 34048 256 12510625 12603176 :=
  scan_sound (by decide +kernel)
private theorem block134 : segment 34304 256 12603176 12703508 :=
  scan_sound (by decide +kernel)
private theorem block135 : segment 34560 256 12703508 12796183 :=
  scan_sound (by decide +kernel)
private theorem block136 : segment 34816 256 12796183 12881193 :=
  scan_sound (by decide +kernel)
private theorem block137 : segment 35072 256 12881193 12981733 :=
  scan_sound (by decide +kernel)
private theorem block138 : segment 35328 256 12981733 13074605 :=
  scan_sound (by decide +kernel)
private theorem block139 : segment 35584 256 13074605 13152054 :=
  scan_sound (by decide +kernel)
private theorem block140 : segment 35840 256 13152054 13248926 :=
  scan_sound (by decide +kernel)
private theorem block141 : segment 36096 192 13248926 13314838 :=
  scan_sound (by decide +kernel)
private theorem joinBlock0 : segment 0 512 0 179916 :=
  @join 0 256 256 0 85755 179916 block0 block1
private theorem joinBlock1 : segment 512 512 179916 363487 :=
  @join 512 256 256 179916 270586 363487 block2 block3
private theorem joinBlock2 : segment 1024 512 363487 548258 :=
  @join 1024 256 256 363487 454549 548258 block4 block5
private theorem joinBlock3 : segment 1536 512 548258 733469 :=
  @join 1536 256 256 548258 646856 733469 block6 block7
private theorem joinBlock4 : segment 2048 512 733469 922153 :=
  @join 2048 256 256 733469 827139 922153 block8 block9
private theorem joinBlock5 : segment 2560 512 922153 1109883 :=
  @join 2560 256 256 922153 1021375 1109883 block10 block11
private theorem joinBlock6 : segment 3072 512 1109883 1298711 :=
  @join 3072 256 256 1109883 1196364 1298711 block12 block13
private theorem joinBlock7 : segment 3584 512 1298711 1487727 :=
  @join 3584 256 256 1298711 1389791 1487727 block14 block15
private theorem joinBlock8 : segment 4096 512 1487727 1670313 :=
  @join 4096 256 256 1487727 1580241 1670313 block16 block17
private theorem joinBlock9 : segment 4608 512 1670313 1864788 :=
  @join 4608 256 256 1670313 1757826 1864788 block18 block19
private theorem joinBlock10 : segment 5120 512 1864788 2036146 :=
  @join 5120 256 256 1864788 1937558 2036146 block20 block21
private theorem joinBlock11 : segment 5632 512 2036146 2234894 :=
  @join 5632 256 256 2036146 2151290 2234894 block22 block23
private theorem joinBlock12 : segment 6144 512 2234894 2416143 :=
  @join 6144 256 256 2234894 2341503 2416143 block24 block25
private theorem joinBlock13 : segment 6656 512 2416143 2608769 :=
  @join 6656 256 256 2416143 2520423 2608769 block26 block27
private theorem joinBlock14 : segment 7168 512 2608769 2796440 :=
  @join 7168 256 256 2608769 2690893 2796440 block28 block29
private theorem joinBlock15 : segment 7680 512 2796440 2978843 :=
  @join 7680 256 256 2796440 2892447 2978843 block30 block31
private theorem joinBlock16 : segment 8192 512 2978843 3165887 :=
  @join 8192 256 256 2978843 3075540 3165887 block32 block33
private theorem joinBlock17 : segment 8704 512 3165887 3360843 :=
  @join 8704 256 256 3165887 3263205 3360843 block34 block35
private theorem joinBlock18 : segment 9216 512 3360843 3553608 :=
  @join 9216 256 256 3360843 3465545 3553608 block36 block37
private theorem joinBlock19 : segment 9728 512 3553608 3740663 :=
  @join 9728 256 256 3553608 3655502 3740663 block38 block39
private theorem joinBlock20 : segment 10240 512 3740663 3932167 :=
  @join 10240 256 256 3740663 3839701 3932167 block40 block41
private theorem joinBlock21 : segment 10752 512 3932167 4110932 :=
  @join 10752 256 256 3932167 4021439 4110932 block42 block43
private theorem joinBlock22 : segment 11264 512 4110932 4273263 :=
  @join 11264 256 256 4110932 4204095 4273263 block44 block45
private theorem joinBlock23 : segment 11776 512 4273263 4481469 :=
  @join 11776 256 256 4273263 4380711 4481469 block46 block47
private theorem joinBlock24 : segment 12288 512 4481469 4680167 :=
  @join 12288 256 256 4481469 4582460 4680167 block48 block49
private theorem joinBlock25 : segment 12800 512 4680167 4869194 :=
  @join 12800 256 256 4680167 4781587 4869194 block50 block51
private theorem joinBlock26 : segment 13312 512 4869194 5055488 :=
  @join 13312 256 256 4869194 4956975 5055488 block52 block53
private theorem joinBlock27 : segment 13824 512 5055488 5224835 :=
  @join 13824 256 256 5055488 5147134 5224835 block54 block55
private theorem joinBlock28 : segment 14336 512 5224835 5430265 :=
  @join 14336 256 256 5224835 5323913 5430265 block56 block57
private theorem joinBlock29 : segment 14848 512 5430265 5625777 :=
  @join 14848 256 256 5430265 5519045 5625777 block58 block59
private theorem joinBlock30 : segment 15360 512 5625777 5818371 :=
  @join 15360 256 256 5625777 5718429 5818371 block60 block61
private theorem joinBlock31 : segment 15872 512 5818371 6004448 :=
  @join 15872 256 256 5818371 5922067 6004448 block62 block63
private theorem joinBlock32 : segment 16384 512 6004448 6176774 :=
  @join 16384 256 256 6004448 6090546 6176774 block64 block65
private theorem joinBlock33 : segment 16896 512 6176774 6371250 :=
  @join 16896 256 256 6176774 6273933 6371250 block66 block67
private theorem joinBlock34 : segment 17408 512 6371250 6555465 :=
  @join 17408 256 256 6371250 6468706 6555465 block68 block69
private theorem joinBlock35 : segment 17920 512 6555465 6761955 :=
  @join 17920 256 256 6555465 6660448 6761955 block70 block71
private theorem joinBlock36 : segment 18432 512 6761955 6921790 :=
  @join 18432 256 256 6761955 6845448 6921790 block72 block73
private theorem joinBlock37 : segment 18944 512 6921790 7107604 :=
  @join 18944 256 256 6921790 7001882 7107604 block74 block75
private theorem joinBlock38 : segment 19456 512 7107604 7297541 :=
  @join 19456 256 256 7107604 7202506 7297541 block76 block77
private theorem joinBlock39 : segment 19968 512 7297541 7498955 :=
  @join 19968 256 256 7297541 7403675 7498955 block78 block79
private theorem joinBlock40 : segment 20480 512 7498955 7675194 :=
  @join 20480 256 256 7498955 7579677 7675194 block80 block81
private theorem joinBlock41 : segment 20992 512 7675194 7870261 :=
  @join 20992 256 256 7675194 7778184 7870261 block82 block83
private theorem joinBlock42 : segment 21504 512 7870261 8065783 :=
  @join 21504 256 256 7870261 7973498 8065783 block84 block85
private theorem joinBlock43 : segment 22016 512 8065783 8254355 :=
  @join 22016 256 256 8065783 8165562 8254355 block86 block87
private theorem joinBlock44 : segment 22528 512 8254355 8454496 :=
  @join 22528 256 256 8254355 8361780 8454496 block88 block89
private theorem joinBlock45 : segment 23040 512 8454496 8629060 :=
  @join 23040 256 256 8454496 8551015 8629060 block90 block91
private theorem joinBlock46 : segment 23552 512 8629060 8844961 :=
  @join 23552 256 256 8629060 8736951 8844961 block92 block93
private theorem joinBlock47 : segment 24064 512 8844961 9027739 :=
  @join 24064 256 256 8844961 8938162 9027739 block94 block95
private theorem joinBlock48 : segment 24576 512 9027739 9192221 :=
  @join 24576 256 256 9027739 9102466 9192221 block96 block97
private theorem joinBlock49 : segment 25088 512 9192221 9375746 :=
  @join 25088 256 256 9192221 9289557 9375746 block98 block99
private theorem joinBlock50 : segment 25600 512 9375746 9570891 :=
  @join 25600 256 256 9375746 9477022 9570891 block100 block101
private theorem joinBlock51 : segment 26112 512 9570891 9751370 :=
  @join 26112 256 256 9570891 9668611 9751370 block102 block103
private theorem joinBlock52 : segment 26624 512 9751370 9966097 :=
  @join 26624 256 256 9751370 9864334 9966097 block104 block105
private theorem joinBlock53 : segment 27136 512 9966097 10120850 :=
  @join 27136 256 256 9966097 10034004 10120850 block106 block107
private theorem joinBlock54 : segment 27648 512 10120850 10325020 :=
  @join 27648 256 256 10120850 10230451 10325020 block108 block109
private theorem joinBlock55 : segment 28160 512 10325020 10529589 :=
  @join 28160 256 256 10325020 10408317 10529589 block110 block111
private theorem joinBlock56 : segment 28672 512 10529589 10711727 :=
  @join 28672 256 256 10529589 10624411 10711727 block112 block113
private theorem joinBlock57 : segment 29184 512 10711727 10897969 :=
  @join 29184 256 256 10711727 10814311 10897969 block114 block115
private theorem joinBlock58 : segment 29696 512 10897969 11073115 :=
  @join 29696 256 256 10897969 10977889 11073115 block116 block117
private theorem joinBlock59 : segment 30208 512 11073115 11252359 :=
  @join 30208 256 256 11073115 11153164 11252359 block118 block119
private theorem joinBlock60 : segment 30720 512 11252359 11447172 :=
  @join 30720 256 256 11252359 11343995 11447172 block120 block121
private theorem joinBlock61 : segment 31232 512 11447172 11634638 :=
  @join 31232 256 256 11447172 11535127 11634638 block122 block123
private theorem joinBlock62 : segment 31744 512 11634638 11807075 :=
  @join 31744 256 256 11634638 11703581 11807075 block124 block125
private theorem joinBlock63 : segment 32256 512 11807075 12010453 :=
  @join 32256 256 256 11807075 11922158 12010453 block126 block127
private theorem joinBlock64 : segment 32768 512 12010453 12202607 :=
  @join 32768 256 256 12010453 12118027 12202607 block128 block129
private theorem joinBlock65 : segment 33280 512 12202607 12422003 :=
  @join 33280 256 256 12202607 12310340 12422003 block130 block131
private theorem joinBlock66 : segment 33792 512 12422003 12603176 :=
  @join 33792 256 256 12422003 12510625 12603176 block132 block133
private theorem joinBlock67 : segment 34304 512 12603176 12796183 :=
  @join 34304 256 256 12603176 12703508 12796183 block134 block135
private theorem joinBlock68 : segment 34816 512 12796183 12981733 :=
  @join 34816 256 256 12796183 12881193 12981733 block136 block137
private theorem joinBlock69 : segment 35328 512 12981733 13152054 :=
  @join 35328 256 256 12981733 13074605 13152054 block138 block139
private theorem joinBlock70 : segment 35840 448 13152054 13314838 :=
  @join 35840 256 192 13152054 13248926 13314838 block140 block141
private theorem joinBlock71 : segment 0 1024 0 363487 :=
  @join 0 512 512 0 179916 363487 joinBlock0 joinBlock1
private theorem joinBlock72 : segment 1024 1024 363487 733469 :=
  @join 1024 512 512 363487 548258 733469 joinBlock2 joinBlock3
private theorem joinBlock73 : segment 2048 1024 733469 1109883 :=
  @join 2048 512 512 733469 922153 1109883 joinBlock4 joinBlock5
private theorem joinBlock74 : segment 3072 1024 1109883 1487727 :=
  @join 3072 512 512 1109883 1298711 1487727 joinBlock6 joinBlock7
private theorem joinBlock75 : segment 4096 1024 1487727 1864788 :=
  @join 4096 512 512 1487727 1670313 1864788 joinBlock8 joinBlock9
private theorem joinBlock76 : segment 5120 1024 1864788 2234894 :=
  @join 5120 512 512 1864788 2036146 2234894 joinBlock10 joinBlock11
private theorem joinBlock77 : segment 6144 1024 2234894 2608769 :=
  @join 6144 512 512 2234894 2416143 2608769 joinBlock12 joinBlock13
private theorem joinBlock78 : segment 7168 1024 2608769 2978843 :=
  @join 7168 512 512 2608769 2796440 2978843 joinBlock14 joinBlock15
private theorem joinBlock79 : segment 8192 1024 2978843 3360843 :=
  @join 8192 512 512 2978843 3165887 3360843 joinBlock16 joinBlock17
private theorem joinBlock80 : segment 9216 1024 3360843 3740663 :=
  @join 9216 512 512 3360843 3553608 3740663 joinBlock18 joinBlock19
private theorem joinBlock81 : segment 10240 1024 3740663 4110932 :=
  @join 10240 512 512 3740663 3932167 4110932 joinBlock20 joinBlock21
private theorem joinBlock82 : segment 11264 1024 4110932 4481469 :=
  @join 11264 512 512 4110932 4273263 4481469 joinBlock22 joinBlock23
private theorem joinBlock83 : segment 12288 1024 4481469 4869194 :=
  @join 12288 512 512 4481469 4680167 4869194 joinBlock24 joinBlock25
private theorem joinBlock84 : segment 13312 1024 4869194 5224835 :=
  @join 13312 512 512 4869194 5055488 5224835 joinBlock26 joinBlock27
private theorem joinBlock85 : segment 14336 1024 5224835 5625777 :=
  @join 14336 512 512 5224835 5430265 5625777 joinBlock28 joinBlock29
private theorem joinBlock86 : segment 15360 1024 5625777 6004448 :=
  @join 15360 512 512 5625777 5818371 6004448 joinBlock30 joinBlock31
private theorem joinBlock87 : segment 16384 1024 6004448 6371250 :=
  @join 16384 512 512 6004448 6176774 6371250 joinBlock32 joinBlock33
private theorem joinBlock88 : segment 17408 1024 6371250 6761955 :=
  @join 17408 512 512 6371250 6555465 6761955 joinBlock34 joinBlock35
private theorem joinBlock89 : segment 18432 1024 6761955 7107604 :=
  @join 18432 512 512 6761955 6921790 7107604 joinBlock36 joinBlock37
private theorem joinBlock90 : segment 19456 1024 7107604 7498955 :=
  @join 19456 512 512 7107604 7297541 7498955 joinBlock38 joinBlock39
private theorem joinBlock91 : segment 20480 1024 7498955 7870261 :=
  @join 20480 512 512 7498955 7675194 7870261 joinBlock40 joinBlock41
private theorem joinBlock92 : segment 21504 1024 7870261 8254355 :=
  @join 21504 512 512 7870261 8065783 8254355 joinBlock42 joinBlock43
private theorem joinBlock93 : segment 22528 1024 8254355 8629060 :=
  @join 22528 512 512 8254355 8454496 8629060 joinBlock44 joinBlock45
private theorem joinBlock94 : segment 23552 1024 8629060 9027739 :=
  @join 23552 512 512 8629060 8844961 9027739 joinBlock46 joinBlock47
private theorem joinBlock95 : segment 24576 1024 9027739 9375746 :=
  @join 24576 512 512 9027739 9192221 9375746 joinBlock48 joinBlock49
private theorem joinBlock96 : segment 25600 1024 9375746 9751370 :=
  @join 25600 512 512 9375746 9570891 9751370 joinBlock50 joinBlock51
private theorem joinBlock97 : segment 26624 1024 9751370 10120850 :=
  @join 26624 512 512 9751370 9966097 10120850 joinBlock52 joinBlock53
private theorem joinBlock98 : segment 27648 1024 10120850 10529589 :=
  @join 27648 512 512 10120850 10325020 10529589 joinBlock54 joinBlock55
private theorem joinBlock99 : segment 28672 1024 10529589 10897969 :=
  @join 28672 512 512 10529589 10711727 10897969 joinBlock56 joinBlock57
private theorem joinBlock100 : segment 29696 1024 10897969 11252359 :=
  @join 29696 512 512 10897969 11073115 11252359 joinBlock58 joinBlock59
private theorem joinBlock101 : segment 30720 1024 11252359 11634638 :=
  @join 30720 512 512 11252359 11447172 11634638 joinBlock60 joinBlock61
private theorem joinBlock102 : segment 31744 1024 11634638 12010453 :=
  @join 31744 512 512 11634638 11807075 12010453 joinBlock62 joinBlock63
private theorem joinBlock103 : segment 32768 1024 12010453 12422003 :=
  @join 32768 512 512 12010453 12202607 12422003 joinBlock64 joinBlock65
private theorem joinBlock104 : segment 33792 1024 12422003 12796183 :=
  @join 33792 512 512 12422003 12603176 12796183 joinBlock66 joinBlock67
private theorem joinBlock105 : segment 34816 1024 12796183 13152054 :=
  @join 34816 512 512 12796183 12981733 13152054 joinBlock68 joinBlock69
private theorem joinBlock106 : segment 0 2048 0 733469 :=
  @join 0 1024 1024 0 363487 733469 joinBlock71 joinBlock72
private theorem joinBlock107 : segment 2048 2048 733469 1487727 :=
  @join 2048 1024 1024 733469 1109883 1487727 joinBlock73 joinBlock74
private theorem joinBlock108 : segment 4096 2048 1487727 2234894 :=
  @join 4096 1024 1024 1487727 1864788 2234894 joinBlock75 joinBlock76
private theorem joinBlock109 : segment 6144 2048 2234894 2978843 :=
  @join 6144 1024 1024 2234894 2608769 2978843 joinBlock77 joinBlock78
private theorem joinBlock110 : segment 8192 2048 2978843 3740663 :=
  @join 8192 1024 1024 2978843 3360843 3740663 joinBlock79 joinBlock80
private theorem joinBlock111 : segment 10240 2048 3740663 4481469 :=
  @join 10240 1024 1024 3740663 4110932 4481469 joinBlock81 joinBlock82
private theorem joinBlock112 : segment 12288 2048 4481469 5224835 :=
  @join 12288 1024 1024 4481469 4869194 5224835 joinBlock83 joinBlock84
private theorem joinBlock113 : segment 14336 2048 5224835 6004448 :=
  @join 14336 1024 1024 5224835 5625777 6004448 joinBlock85 joinBlock86
private theorem joinBlock114 : segment 16384 2048 6004448 6761955 :=
  @join 16384 1024 1024 6004448 6371250 6761955 joinBlock87 joinBlock88
private theorem joinBlock115 : segment 18432 2048 6761955 7498955 :=
  @join 18432 1024 1024 6761955 7107604 7498955 joinBlock89 joinBlock90
private theorem joinBlock116 : segment 20480 2048 7498955 8254355 :=
  @join 20480 1024 1024 7498955 7870261 8254355 joinBlock91 joinBlock92
private theorem joinBlock117 : segment 22528 2048 8254355 9027739 :=
  @join 22528 1024 1024 8254355 8629060 9027739 joinBlock93 joinBlock94
private theorem joinBlock118 : segment 24576 2048 9027739 9751370 :=
  @join 24576 1024 1024 9027739 9375746 9751370 joinBlock95 joinBlock96
private theorem joinBlock119 : segment 26624 2048 9751370 10529589 :=
  @join 26624 1024 1024 9751370 10120850 10529589 joinBlock97 joinBlock98
private theorem joinBlock120 : segment 28672 2048 10529589 11252359 :=
  @join 28672 1024 1024 10529589 10897969 11252359 joinBlock99 joinBlock100
private theorem joinBlock121 : segment 30720 2048 11252359 12010453 :=
  @join 30720 1024 1024 11252359 11634638 12010453 joinBlock101 joinBlock102
private theorem joinBlock122 : segment 32768 2048 12010453 12796183 :=
  @join 32768 1024 1024 12010453 12422003 12796183 joinBlock103 joinBlock104
private theorem joinBlock123 : segment 34816 1472 12796183 13314838 :=
  @join 34816 1024 448 12796183 13152054 13314838 joinBlock105 joinBlock70
private theorem joinBlock124 : segment 0 4096 0 1487727 :=
  @join 0 2048 2048 0 733469 1487727 joinBlock106 joinBlock107
private theorem joinBlock125 : segment 4096 4096 1487727 2978843 :=
  @join 4096 2048 2048 1487727 2234894 2978843 joinBlock108 joinBlock109
private theorem joinBlock126 : segment 8192 4096 2978843 4481469 :=
  @join 8192 2048 2048 2978843 3740663 4481469 joinBlock110 joinBlock111
private theorem joinBlock127 : segment 12288 4096 4481469 6004448 :=
  @join 12288 2048 2048 4481469 5224835 6004448 joinBlock112 joinBlock113
private theorem joinBlock128 : segment 16384 4096 6004448 7498955 :=
  @join 16384 2048 2048 6004448 6761955 7498955 joinBlock114 joinBlock115
private theorem joinBlock129 : segment 20480 4096 7498955 9027739 :=
  @join 20480 2048 2048 7498955 8254355 9027739 joinBlock116 joinBlock117
private theorem joinBlock130 : segment 24576 4096 9027739 10529589 :=
  @join 24576 2048 2048 9027739 9751370 10529589 joinBlock118 joinBlock119
private theorem joinBlock131 : segment 28672 4096 10529589 12010453 :=
  @join 28672 2048 2048 10529589 11252359 12010453 joinBlock120 joinBlock121
private theorem joinBlock132 : segment 32768 3520 12010453 13314838 :=
  @join 32768 2048 1472 12010453 12796183 13314838 joinBlock122 joinBlock123
private theorem joinBlock133 : segment 0 8192 0 2978843 :=
  @join 0 4096 4096 0 1487727 2978843 joinBlock124 joinBlock125
private theorem joinBlock134 : segment 8192 8192 2978843 6004448 :=
  @join 8192 4096 4096 2978843 4481469 6004448 joinBlock126 joinBlock127
private theorem joinBlock135 : segment 16384 8192 6004448 9027739 :=
  @join 16384 4096 4096 6004448 7498955 9027739 joinBlock128 joinBlock129
private theorem joinBlock136 : segment 24576 8192 9027739 12010453 :=
  @join 24576 4096 4096 9027739 10529589 12010453 joinBlock130 joinBlock131
private theorem joinBlock137 : segment 0 16384 0 6004448 :=
  @join 0 8192 8192 0 2978843 6004448 joinBlock133 joinBlock134
private theorem joinBlock138 : segment 16384 16384 6004448 12010453 :=
  @join 16384 8192 8192 6004448 9027739 12010453 joinBlock135 joinBlock136
private theorem joinBlock139 : segment 0 32768 0 12010453 :=
  @join 0 16384 16384 0 6004448 12010453 joinBlock137 joinBlock138
private theorem joinBlock140 : segment 0 36288 0 13314838 :=
  @join 0 32768 3520 0 12010453 13314838 joinBlock139 joinBlock132

private theorem theta_nat_upper (n : ℕ) : primeThetaNat n ≤ (557 / 500 : ℝ) * n := by
  by_cases hn : 36288 ≤ n
  · exact primeThetaNat_thirty_tail hn
  · have hu := total_upper (not_le.mp hn)
    have hz := (joinBlock140 (by decide : totalUpper 0 ≤ 0)).2 n (Nat.zero_le _) (by omega)
    have hi : (693147181 : ℝ) * (totalUpper n : ℝ) * 500 ≤ 557 * (n : ℝ) * 256 * 1000000000 :=
      by exact_mod_cast (of_decide_eq_true hz)
    linarith

def B21PrimorialUpper4PowerBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) ≤ C ^ n

private theorem log_upper_base : (557 / 500 : ℝ) ≤ Real.log (3046520135280 / 1000000000000) := by
  have h2 := crowdsharp_log_dyadic_atanh (y := 2) (t := 1 / 3)
    (l := 0) (u := 1) 0 20 (by norm_num) (by norm_num) (by norm_num)
    (Real.log_nonneg (by norm_num)) (by linarith [Real.log_two_lt_d9])
  have hlower : (693147180559945309 : ℝ) / 10 ^ 18 ≤ Real.log 2 := by
    refine le_trans ?_ h2.1
    norm_num [Finset.sum_range_succ]
  have h := crowdsharp_log_dyadic_atanh (y := 3046520135280 / 1000000000000)
    (t := 1046520135280 / 5046520135280)
    (l := 693147180559945309 / 10 ^ 18) (u := 1) 1 14 (by norm_num) (by norm_num) (by norm_num)
    hlower (by linarith [Real.log_two_lt_d9])
  refine le_trans ?_ h.1
  norm_num [Finset.sum_range_succ]

theorem target_bound : B21PrimorialUpper4PowerBound (3046520135280 / 1000000000000 : ℝ) := by
  intro n hn
  have he : (Finset.Icc 1 n).filter Nat.Prime = (Finset.range (n + 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, h⟩, hp⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨h, hp⟩
      exact ⟨⟨hp.pos, by omega⟩, hp⟩
  rw [he]
  change (_root_.primorial n : ℝ) ≤ (3046520135280 / 1000000000000 : ℝ) ^ n
  have hp : (0 : ℝ) < _root_.primorial n := by exact_mod_cast primorial_pos n
  apply (Real.log_le_log_iff hp (by positivity)).mp
  rw [Real.log_pow, ← primeThetaNat_eq_log_primorial]
  have h := mul_le_mul_of_nonneg_left log_upper_base (by positivity : (0 : ℝ) ≤ n)
  linarith [theta_nat_upper n]

end SharpBounds

#print axioms SharpBounds.target_bound
