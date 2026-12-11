import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.NumberTheory.LSeries.WeakPNT
/- Source: JacobsthalFormal.PrimeChebyshevV28, EulerCellRH / JacobsthalFormal. -/
section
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

/- Source: JacobsthalFormal.PrimeWeightedSumV28, EulerCellRH / JacobsthalFormal. -/
section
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

/- Source: JacobsthalFormal.PrimeFactorialLowerV28, EulerCellRH / JacobsthalFormal. -/
section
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

/- Source: JacobsthalFormal.PrimePowerCorrectionV28, EulerCellRH / JacobsthalFormal. -/
section
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- Exact contribution of higher prime powers after separating 1/p. -/
def primePowerCorrection (n : ℕ) : ℝ :=
  ∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/((p:ℝ)*((p:ℝ)-1))

/-- A telescoping potential for the correction over all integers above m. -/
def primePowerTailPotential (m : ℕ) : ℝ := (Real.log ((m:ℝ)+1)+1)/(m:ℝ)

theorem primePowerTailPotential_nonneg {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ primePowerTailPotential m := by
  unfold primePowerTailPotential
  apply div_nonneg
  · have h : 0 ≤ Real.log ((m:ℝ)+1) := Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) m; linarith)
    linarith
  · positivity

theorem primePowerCorrection_nonneg (n : ℕ) : 0 ≤ primePowerCorrection n := by
  apply Finset.sum_nonneg
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2
  apply div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))
  have h : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
  exact mul_nonneg (by positivity) (sub_nonneg.mpr h.le)

theorem primePowerCorrection_mono : Monotone primePowerCorrection := by
  intro n m hnm
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  · intro p hp _
    have hprime := (Finset.mem_filter.mp hp).2
    apply div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))
    have h : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h.le)

/-- A one-step logarithm inequality pays for every integer's correction,
so discarding composite integers improves the estimate. -/
theorem primePowerCorrection_cell {a : ℝ} (ha : 1 ≤ a) :
    Real.log (a+1)/((a+1)*a) ≤ (Real.log (a+1)+1)/a-(Real.log (a+2)+1)/(a+1) := by
  have ha0 : 0 < a := by linarith
  have hap : 0 < a+1 := by linarith
  have haq : 0 < a+2 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos haq hap)
  rw [Real.log_div haq.ne' hap.ne'] at h
  have he : (a+2)/(a+1)-1=1/(a+1) := by field_simp; ring
  rw [he] at h
  have hi : 1/(a+1) ≤ 1/a := div_le_div_of_nonneg_left (by norm_num) ha0 (by linarith)
  have hl : Real.log (a+2)-Real.log (a+1) ≤ 1/a := h.trans hi
  have hm := mul_le_mul_of_nonneg_right hl (inv_pos.mpr hap).le
  have he2 : (Real.log (a+1)+1)/a-(Real.log (a+2)+1)/(a+1)-
      Real.log (a+1)/((a+1)*a) =
      (1/a-(Real.log (a+2)-Real.log (a+1)))/(a+1) := by field_simp; ring
  have hnon := div_nonneg (sub_nonneg.mpr hl) hap.le
  linarith [he2]

theorem primePowerCorrection_tail {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    primePowerCorrection n ≤ primePowerCorrection m+
      primePowerTailPotential m-primePowerTailPotential n := by
  induction n, hmn using Nat.le_induction with
  | base => linarith
  | succ n hmn ih =>
    have hn : 1 ≤ n := hm.trans hmn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hc := primePowerCorrection_cell hn'
    have he : primePowerCorrection (n+1)=primePowerCorrection n+
      if Nat.Prime (n+1) then Real.log ((n:ℝ)+1)/(((n:ℝ)+1)*(n:ℝ)) else 0 := by
      simp [primePowerCorrection,Finset.sum_filter,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
    rw [he]
    have hp : primePowerTailPotential (n+1)=(Real.log ((n:ℝ)+2)+1)/((n:ℝ)+1) := by
      simp [primePowerTailPotential,Nat.cast_add,Nat.cast_one]; congr 2 <;> ring
    rw [hp]
    dsimp [primePowerTailPotential] at ih ⊢
    split_ifs
    · linarith
    · have hlog : 0 ≤ Real.log ((n:ℝ)+1)/(((n:ℝ)+1)*(n:ℝ)) := by
        apply div_nonneg (Real.log_nonneg (by linarith))
        positivity
      linarith

/-- A tunable uniform bound: keep all primes up to m exactly and bound only
the remaining tail. There is no upper endpoint restriction on n. -/
theorem primePowerCorrection_uniform {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    primePowerCorrection n ≤ primePowerCorrection m+primePowerTailPotential m := by
  rcases le_total m n with hmn | hnm
  · exact (primePowerCorrection_tail hm hmn).trans
      (by linarith [primePowerTailPotential_nonneg (hm.trans hmn)])
  · exact (primePowerCorrection_mono hnm).trans
      (le_add_of_nonneg_right (primePowerTailPotential_nonneg hm))
end
end JacobsthalFormal
end

/- Source: JacobsthalFormal.PrimeWeightedLowerCoreV224, EulerCellRH / JacobsthalFormal. -/
section
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- Separate the higher-power correction without discarding its sign. -/
theorem prime_geometric_sum_split (n : ℕ) :
    (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/((p:ℝ)-1)) =
      (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ))+
        primePowerCorrection n := by
  rw [primePowerCorrection,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
  field_simp [show (p:ℝ) ≠ 0 by linarith,show (p:ℝ)-1 ≠ 0 by linarith]
  <;> ring

/-- The matching lower estimate retains the exact factorial endpoint and
all higher-prime-power corrections. -/
theorem prime_weighted_sum_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n:ℝ)-1+1/(n:ℝ)-primePowerCorrection n ≤
      ∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ) := by
  have hl := log_factorial_lower n hn
  have hu := log_factorial_le_prime_geometric_sum n
  rw [prime_geometric_sum_split] at hu
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (mul_le_mul_iff_right₀ hn0).mp
  have he : (n:ℝ)*(1/(n:ℝ))=1 := by field_simp
  nlinarith

/-- Uniform lower weighted-prime estimate with a tunable finite correction. -/
theorem prime_weighted_sum_lower_uniform {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n:ℝ)-1+1/(n:ℝ)-
      (primePowerCorrection m+primePowerTailPotential m) ≤
        ∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ) := by
  have h := prime_weighted_sum_lower n hn
  have hQ := primePowerCorrection_uniform hm n
  linarith

end
end JacobsthalFormal
end

/- Source: JacobsthalFormal.PrimeFactorialUpperV216, EulerCellRH / JacobsthalFormal. -/
section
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

/- Source: JacobsthalFormal.PrimePowerUpperV215, EulerCellRH / JacobsthalFormal. -/
section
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

/- Source: JacobsthalLean.NatInterval, EulerCellRH / JacobsthalFormal. -/
section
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
set_option maxHeartbeats 400000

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

/- Source: JacobsthalFormal.LogarithmCertificateData, EulerCellRH / JacobsthalFormal. -/
section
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

/- Source: JacobsthalFormal.IntervalSoundness, EulerCellRH / JacobsthalFormal. -/
section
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

/- Source: JacobsthalFormal.ExponentialRemainder, EulerCellRH / JacobsthalFormal. -/
section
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

/- Source: JacobsthalFormal.ExponentialSoundness, EulerCellRH / JacobsthalFormal. -/
section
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

/- Source: JacobsthalFormal.LogarithmRemainder, EulerCellRH / JacobsthalFormal. -/
section
set_option maxHeartbeats 400000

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

/- Source: JacobsthalFormal.LogarithmSoundness, EulerCellRH / JacobsthalFormal. -/
section
set_option maxHeartbeats 400000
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

abbrev abstractScalar (mul : NIV → NIV → NIV)
    (divide : NIV → NIV → Option NIV)
    (natIv : Nat → NIV)
    (add : NIV → NIV → NIV)
    (subtract : NIV → NIV → Option NIV)
    (sqrtIter : NIV → Nat → Option NIV)
    (artanh : NIV → Nat → Nat → NIV → NIV → Option NIV)
    (yScaled : Nat) : Option NIV :=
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

/- Source: JacobsthalFormal.FastLogarithm, EulerCellRH / JacobsthalFormal. -/
section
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

/- Source: JacobsthalFormal.LogarithmCertificate, EulerCellRH / JacobsthalFormal. -/
section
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
abbrev abstractCertified (opMul : NIV → NIV → NIV)
    (opDiv : NIV → NIV → Option NIV)
    (opNat : Nat → NIV)
    (opAdd : NIV → NIV → NIV)
    (opSub : NIV → NIV → Option NIV)
    (opTrace : NIV → Nat → NIV → NIV → List (NIV × NIV) → Bool)
    (c : LogSeriesCertificate) : Option NIV := do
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

abbrev abstractLog (opMul : NIV → NIV → NIV)
    (opDiv : NIV → NIV → Option NIV)
    (opNat : Nat → NIV)
    (opAdd : NIV → NIV → NIV)
    (opSub : NIV → NIV → Option NIV)
    (opLoop : NIV → Nat → Nat → NIV → NIV → Option NIV)
    (a : NIV) : Option NIV := do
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

/- Source: JacobsthalFormal.CertifiedFastLogarithm, EulerCellRH / JacobsthalFormal. -/
section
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

/- Source: JacobsthalFormal.PrimePowerUpperLogsV215, EulerCellRH / JacobsthalFormal. -/
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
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

/- Source: JacobsthalFormal.PrimePowerUpperCertificateV215, EulerCellRH / JacobsthalFormal. -/
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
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

/- Source: JacobsthalFormal.SupportAbelIdentityV215, EulerCellRH / JacobsthalFormal. -/
section
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

def supportCumulative (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k

theorem supportCumulative_measurable (c : ℕ → ℝ) : Measurable (supportCumulative c) :=
  (measurable_of_countable (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, c k)).comp Nat.measurable_floor

theorem supportCumulative_integrable (c : ℕ → ℝ) (a b : ℝ) :
    IntegrableOn (supportCumulative c) (Set.Icc a b) := by
  apply Measure.integrableOn_of_bounded (M := ∑ k ∈ Finset.Icc 0 ⌊b⌋₊, ‖c k‖)
    (measure_Icc_lt_top.ne) (supportCumulative_measurable c).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor ht.2)) (fun _ _ _ => norm_nonneg _)

/-- Exact Abel error identity for any cumulative sequence and C1 comparison
primitive. No analytic estimate on that sequence is assumed here. -/
theorem support_abel_error_identity (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hG : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ G t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hdG : ContinuousOn (deriv G) (Set.Icc a b)) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*c k =
      (∫ t in a..b, f t*deriv G t) + f b*(supportCumulative c b-G b) -
      f a*(supportCumulative c a-G a) -
      ∫ t in a..b, deriv f t*(supportCumulative c t-G t) := by
  have hfc : ContinuousOn f (Set.Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Set.Icc a b) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hdf.integrableOn_Icc)
  have hdGi : IntervalIntegrable (deriv G) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hdG.integrableOn_Icc)
  have hdfA : IntervalIntegrable (fun t => deriv f t*supportCumulative c t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact (supportCumulative_integrable c a b).continuousOn_mul hdf isCompact_Icc
  have hdfG : IntervalIntegrable (fun t => deriv f t*G t) volume a b :=
    hdfi.mul_continuousOn (by simpa only [Set.uIcc_of_le hab] using hGc)
  have hfGp : IntervalIntegrable (fun t => f t*deriv G t) volume a b :=
    hdGi.continuousOn_mul (by simpa only [Set.uIcc_of_le hab] using hfc)
  have habelf := sum_mul_eq_sub_sub_integral_mul c ha hab hf hdf.integrableOn_Icc
  rw [← integral_of_le hab] at habelf
  have hparts := integral_deriv_mul_eq_sub
    (fun t ht => (hf t (by simpa only [Set.uIcc_of_le hab] using ht)).hasDerivAt)
    (fun t ht => (hG t (by simpa only [Set.uIcc_of_le hab] using ht)).hasDerivAt)
    hdfi hdGi
  rw [integral_add hdfG hfGp] at hparts
  simp_rw [mul_sub]
  rw [integral_sub hdfA hdfG]
  change _ = _ at habelf
  dsimp only [supportCumulative] at *
  linarith

end
end JacobsthalFormal
end

/- Source: JacobsthalFormal.SupportAbelBoundsV215, EulerCellRH / JacobsthalFormal. -/
section
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

theorem support_abel_error_integrable (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hG : ContinuousOn G (Set.Icc a b))
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    IntervalIntegrable (fun t => deriv f t*(supportCumulative c t-G t)) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  have hE : IntegrableOn (fun t => supportCumulative c t-G t) (Set.Icc a b) :=
    (supportCumulative_integrable c a b).sub hG.integrableOn_Icc
  exact IntegrableOn.continuousOn_mul hdf hE isCompact_Icc

/-- An increasing weight needs a lower error bound throughout the interval
and only an upper error bound at the right endpoint. -/
theorem support_abel_upper_increasing (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b δ ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hG : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ G t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hdG : ContinuousOn (deriv G) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hinc : ∀ t ∈ Set.Icc a b, 0 ≤ deriv f t)
    (hlower : ∀ t ∈ Set.Icc a b, -δ ≤ supportCumulative c t-G t)
    (hupper : supportCumulative c b-G b ≤ ε) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*c k ≤
      (∫ t in a..b, f t*deriv G t) + (ε+δ)*f b := by
  have hGc : ContinuousOn G (Set.Icc a b) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hdf.integrableOn_Icc
  have hEi := support_abel_error_integrable c hab hGc hdf
  have hmono := integral_mono_on hab (hdfi.mul_const (-δ)) hEi
    (fun t ht => mul_le_mul_of_nonneg_left (hlower t ht) (hinc t ht))
  rw [intervalIntegral.integral_mul_const, integral_deriv_eq_sub
    (fun t ht => hf t (by simpa only [Set.uIcc_of_le hab] using ht)) hdfi] at hmono
  have hb := mul_le_mul_of_nonneg_left hupper hfb
  have ha' := mul_le_mul_of_nonneg_left (hlower a ⟨le_rfl,hab⟩) hfa
  rw [support_abel_error_identity c ha hab hf hG hdf hdG]
  nlinarith

/-- A decreasing weight needs an upper error bound throughout the interval
and only a lower error bound at the left endpoint. -/
theorem support_abel_upper_decreasing (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b δ ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hG : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ G t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hdG : ContinuousOn (deriv G) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Set.Icc a b, deriv f t ≤ 0)
    (hupper : ∀ t ∈ Set.Icc a b, supportCumulative c t-G t ≤ ε)
    (hlower : -δ ≤ supportCumulative c a-G a) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*c k ≤
      (∫ t in a..b, f t*deriv G t) + (ε+δ)*f a := by
  have hGc : ContinuousOn G (Set.Icc a b) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hdf.integrableOn_Icc
  have hEi := support_abel_error_integrable c hab hGc hdf
  have hmono := integral_mono_on hab (hdfi.mul_const ε) hEi
    (fun t ht => mul_le_mul_of_nonpos_left (hupper t ht) (hdec t ht))
  rw [intervalIntegral.integral_mul_const, integral_deriv_eq_sub
    (fun t ht => hf t (by simpa only [Set.uIcc_of_le hab] using ht)) hdfi] at hmono
  have hb := mul_le_mul_of_nonneg_left (hupper b ⟨hab,le_rfl⟩) hfb
  have ha' := mul_le_mul_of_nonneg_left hlower hfa
  rw [support_abel_error_identity c ha hab hf hG hdf hdG]
  nlinarith

end
end JacobsthalFormal
end

/- Source: JacobsthalFormal.PrimeWeightedRealV215, EulerCellRH / JacobsthalFormal. -/
section
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

/-- The log-weighted prime measure, including the prime two. -/
def primeLogWeight (p : ℕ) : ℝ := if p.Prime then Real.log (p:ℝ)/(p:ℝ) else 0

theorem primeLogWeight_cumulative (t : ℝ) :
    supportCumulative primeLogWeight t =
      ∑ p ∈ (Finset.range (⌊t⌋₊+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ) := by
  simp only [supportCumulative, primeLogWeight, Finset.sum_filter]
  congr 1
  ext p
  simp only [Finset.mem_Icc, Finset.mem_range]
  omega

/-- No rounding loss remains: the positive Stirling endpoint absorbs the floor gap. -/
theorem primeLogWeight_cumulative_lower {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 1 ≤ t) :
    Real.log t - 1 - (primePowerCorrection m+primePowerTailPotential m) ≤
      supportCumulative primeLogWeight t := by
  have hn : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have hnR : (0:ℝ) < ⌊t⌋₊ := by exact_mod_cast (show 0 < ⌊t⌋₊ by omega)
  have ht0 : 0<t := by linarith
  have h := prime_weighted_sum_lower_uniform hm ⌊t⌋₊ hn
  have hl := Real.log_le_sub_one_of_pos (div_pos ht0 hnR)
  rw [Real.log_div ht0.ne' hnR.ne'] at hl
  have hf : t < (⌊t⌋₊:ℝ)+1 := Nat.lt_floor_add_one t
  have hg : t/(⌊t⌋₊:ℝ)-1 ≤ 1/(⌊t⌋₊:ℝ) := by
    apply (le_div_iff₀ hnR).mpr
    have he : (t/(⌊t⌋₊:ℝ)-1)*(⌊t⌋₊:ℝ)=t-(⌊t⌋₊:ℝ) := by field_simp
    rw [he]
    linarith
  rw [primeLogWeight_cumulative]
  linarith

theorem primeLogWeight_cumulative_upper {t : ℝ} (ht : 36288 ≤ t) :
    supportCumulative primeLogWeight t ≤ Real.log t - 337/1000 := by
  have hn : 36288 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have hn0 : (0:ℝ) < ⌊t⌋₊ := by exact_mod_cast (show 0 < ⌊t⌋₊ by omega)
  have h := prime_weighted_sum_upper_tail hn
  have hl := Real.log_le_log hn0 (Nat.floor_le (by linarith : 0 ≤ t))
  rw [primeLogWeight_cumulative]
  linarith

def primeLogTailWidth (m : ℕ) : ℝ := 663/1000+primePowerCorrection m+primePowerTailPotential m

/-- Global comparison for increasing weights, with a tunable elementary error. -/
theorem primeLogWeighted_upper_increasing {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {f : ℝ → ℝ} (ha : 36288 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hinc : ∀ t ∈ Set.Icc a b, 0 ≤ deriv f t) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*primeLogWeight k) ≤
      (∫ t in a..b, f t/t) + primeLogTailWidth m*f b := by
  have hlog : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ Real.log t := by
    intro t ht
    exact (Real.hasDerivAt_log (by linarith [ht.1] : t≠0)).differentiableAt
  have hdlog : ContinuousOn (deriv Real.log) (Set.Icc a b) := by
    have hc : ContinuousOn (fun t : ℝ => 1/t) (Set.Icc a b) :=
      continuousOn_const.div continuousOn_id (fun t ht => by change t≠0; linarith [ht.1])
    apply hc.congr
    intro t ht
    simpa only [one_div] using (Real.hasDerivAt_log (by linarith [ht.1] : t≠0)).deriv
  have h := support_abel_upper_increasing primeLogWeight (G := Real.log)
    (δ := 1+(primePowerCorrection m+primePowerTailPotential m)) (ε := -(337/1000))
    (by linarith) hab hf hlog hdf hdlog hfa hfb hinc
    (fun t ht => by have h := primeLogWeight_cumulative_lower hm (show 1≤t by linarith [ht.1]); linarith)
    (by have h := primeLogWeight_cumulative_upper (ha.trans hab); linarith)
  convert h using 1
  simp only [Real.deriv_log, mul_one_div, primeLogTailWidth]
  congr 1 <;> ring

theorem primeLogWeighted_upper_decreasing {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {f : ℝ → ℝ} (ha : 36288 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Set.Icc a b, deriv f t ≤ 0) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*primeLogWeight k) ≤
      (∫ t in a..b, f t/t) + primeLogTailWidth m*f a := by
  have hlog : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ Real.log t := by
    intro t ht
    exact (Real.hasDerivAt_log (by linarith [ht.1] : t≠0)).differentiableAt
  have hdlog : ContinuousOn (deriv Real.log) (Set.Icc a b) := by
    have hc : ContinuousOn (fun t : ℝ => 1/t) (Set.Icc a b) :=
      continuousOn_const.div continuousOn_id (fun t ht => by change t≠0; linarith [ht.1])
    apply hc.congr
    intro t ht
    simpa only [one_div] using (Real.hasDerivAt_log (by linarith [ht.1] : t≠0)).deriv
  have h := support_abel_upper_decreasing primeLogWeight (G := Real.log)
    (δ := 1+(primePowerCorrection m+primePowerTailPotential m)) (ε := -(337/1000))
    (by linarith) hab hf hlog hdf hdlog hfa hfb hdec
    (fun t ht => by have h := primeLogWeight_cumulative_upper (ha.trans ht.1); linarith)
    (by have h := primeLogWeight_cumulative_lower hm (show 1≤a by linarith); linarith)
  convert h using 1
  simp only [Real.deriv_log, mul_one_div, primeLogTailWidth]
  congr 1 <;> ring
end
end JacobsthalFormal
end

/- Source: JacobsthalFormal.SupportPrimeHarmonicV215, EulerCellRH / JacobsthalFormal. -/
section
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

def supportPrimeReciprocal (p : ℕ) : ℝ := if Nat.Prime p then 1/(p : ℝ) else 0
def supportPrimeHarmonic (t : ℝ) : ℝ := supportCumulative supportPrimeReciprocal t
def supportPrimeError (B t : ℝ) : ℝ := supportPrimeHarmonic t - (Real.log (Real.log t)+B)
def supportPrimeWindow (a b : ℝ) : Finset ℕ := (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
def supportPrimeWeighted (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ supportPrimeWindow a b, f p/(p : ℝ)

theorem supportPrimeWindow_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} :
    p ∈ supportPrimeWindow a b ↔ a < p ∧ (p : ℝ) ≤ b ∧ Nat.Prime p := by
  simp only [supportPrimeWindow,Finset.mem_filter,Finset.mem_Ioc,Nat.floor_lt ha,Nat.le_floor_iff hb]
  tauto

theorem supportPrimeWeighted_eq (a b : ℝ) (f : ℝ → ℝ) :
    supportPrimeWeighted a b f =
      ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f p*supportPrimeReciprocal p := by
  unfold supportPrimeWeighted supportPrimeWindow
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  simp only [supportPrimeReciprocal]
  split_ifs <;> simp [div_eq_mul_inv]

theorem support_loglog_hasDeriv {t B : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => Real.log (Real.log x)+B) (1/(t*Real.log t)) t := by
  have ht0 : 0 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos ht
  convert ((Real.hasDerivAt_log ht0.ne').log hL.ne').add_const B using 1 <;> field_simp <;> ring

theorem support_loglog_deriv_continuous {a b B : ℝ} (ha : 1 < a) :
    ContinuousOn (deriv (fun x : ℝ => Real.log (Real.log x)+B)) (Set.Icc a b) := by
  have hc : ContinuousOn (fun x : ℝ => 1/(x*Real.log x)) (Set.Icc a b) := by
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_id.log ?_)) ?_
    · intro t ht
      change t ≠ 0
      linarith [ht.1]
    · intro t ht
      change t*Real.log t ≠ 0
      have ht1 : 1<t := ha.trans_le ht.1
      exact (mul_pos (by linarith) (Real.log_pos ht1)).ne'
  apply hc.congr
  intro t ht
  exact (support_loglog_hasDeriv (B := B) (ha.trans_le ht.1)).deriv

/-- The paper's increasing-weight prime sum comparison, with the error
hypotheses stated explicitly rather than assumed as external axioms. -/
theorem supportPrimeWeighted_upper_increasing {a b B δ ε : ℝ} {f : ℝ → ℝ}
    (ha : 1 < a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hinc : ∀ t ∈ Set.Icc a b, 0 ≤ deriv f t)
    (hlower : ∀ t ∈ Set.Icc a b, -δ ≤ supportPrimeError B t)
    (hupper : supportPrimeError B b ≤ ε) :
    supportPrimeWeighted a b f ≤ (∫ t in a..b, f t/(t*Real.log t)) + (ε+δ)*f b := by
  have hG : ∀ t ∈ Set.Icc a b,
      DifferentiableAt ℝ (fun x => Real.log (Real.log x)+B) t :=
    fun t ht => (support_loglog_hasDeriv (ha.trans_le ht.1)).differentiableAt
  have h := support_abel_upper_increasing supportPrimeReciprocal (by linarith) hab hf hG hdf
    (support_loglog_deriv_continuous ha) hfa hfb hinc hlower hupper
  rw [← supportPrimeWeighted_eq] at h
  have he : (∫ t in a..b, f t*deriv (fun x => Real.log (Real.log x)+B) t) =
      ∫ t in a..b, f t/(t*Real.log t) := by
    apply integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using ht
    dsimp only
    rw [(support_loglog_hasDeriv (B := B) (ha.trans_le ht'.1)).deriv]
    ring
  rwa [he] at h

theorem supportPrimeWeighted_upper_decreasing {a b B δ ε : ℝ} {f : ℝ → ℝ}
    (ha : 1 < a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Set.Icc a b, deriv f t ≤ 0)
    (hupper : ∀ t ∈ Set.Icc a b, supportPrimeError B t ≤ ε)
    (hlower : -δ ≤ supportPrimeError B a) :
    supportPrimeWeighted a b f ≤ (∫ t in a..b, f t/(t*Real.log t)) + (ε+δ)*f a := by
  have hG : ∀ t ∈ Set.Icc a b,
      DifferentiableAt ℝ (fun x => Real.log (Real.log x)+B) t :=
    fun t ht => (support_loglog_hasDeriv (ha.trans_le ht.1)).differentiableAt
  have h := support_abel_upper_decreasing supportPrimeReciprocal (by linarith) hab hf hG hdf
    (support_loglog_deriv_continuous ha) hfa hfb hdec hupper hlower
  rw [← supportPrimeWeighted_eq] at h
  have he : (∫ t in a..b, f t*deriv (fun x => Real.log (Real.log x)+B) t) =
      ∫ t in a..b, f t/(t*Real.log t) := by
    apply integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using ht
    dsimp only
    rw [(support_loglog_hasDeriv (B := B) (ha.trans_le ht'.1)).deriv]
    ring
  rwa [he] at h

end
end JacobsthalFormal
end

/- Source: JacobsthalFormal.SupportLogWeightedTailV215, EulerCellRH / JacobsthalFormal. -/
section
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

/-- Divide the test weight by log before switching from reciprocal to log-weighted primes. -/
theorem supportPrimeWeighted_logWeight_eq (a b : ℝ) (f : ℝ → ℝ) :
    supportPrimeWeighted a b f =
      ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (f p/Real.log p)*primeLogWeight p := by
  unfold supportPrimeWeighted supportPrimeWindow
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  unfold primeLogWeight
  split_ifs with hprime
  · have hlog : Real.log (p:ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hprime.one_lt : (1:ℝ)<p)).ne'
    field_simp
  · simp

/-- An unconditional reciprocal-prime comparison beyond 36288. The monotonicity
condition belongs to f/log, not f. No global harmonic-error conjecture is used. -/
theorem supportPrimeWeighted_log_tail_increasing {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {f : ℝ → ℝ} (ha : 36288 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun x => f x/Real.log x) t)
    (hdf : ContinuousOn (deriv (fun x => f x/Real.log x)) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hinc : ∀ t ∈ Set.Icc a b, 0 ≤ deriv (fun x => f x/Real.log x) t) :
    supportPrimeWeighted a b f ≤ (∫ t in a..b, f t/(t*Real.log t)) +
      primeLogTailWidth m*f b/Real.log b := by
  have h := primeLogWeighted_upper_increasing hm ha hab hf hdf
    (div_nonneg hfa (Real.log_nonneg (by linarith)))
    (div_nonneg hfb (Real.log_nonneg (by linarith))) hinc
  rw [← supportPrimeWeighted_logWeight_eq] at h
  convert h using 1
  congr 1
  · congr 1
    ext t
    ring
  · ring

theorem supportPrimeWeighted_log_tail_decreasing {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {f : ℝ → ℝ} (ha : 36288 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun x => f x/Real.log x) t)
    (hdf : ContinuousOn (deriv (fun x => f x/Real.log x)) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Set.Icc a b, deriv (fun x => f x/Real.log x) t ≤ 0) :
    supportPrimeWeighted a b f ≤ (∫ t in a..b, f t/(t*Real.log t)) +
      primeLogTailWidth m*f a/Real.log a := by
  have h := primeLogWeighted_upper_decreasing hm ha hab hf hdf
    (div_nonneg hfa (Real.log_nonneg (by linarith)))
    (div_nonneg hfb (Real.log_nonneg (by linarith))) hdec
  rw [← supportPrimeWeighted_logWeight_eq] at h
  convert h using 1
  congr 1
  · congr 1
    ext t
    ring
  · ring

/-- A generic calculus helper for the transformed prime-sum weight. -/
theorem support_div_log_deriv_continuous {a b : ℝ} {f : ℝ → ℝ} (ha : 1<a)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    ContinuousOn (deriv (fun t => f t/Real.log t)) (Set.Icc a b) := by
  have hfc : ContinuousOn f (Set.Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hlog : ContinuousOn Real.log (Set.Icc a b) :=
    continuousOn_id.log (fun t ht => by change t≠0; linarith [ht.1])
  have hinv : ContinuousOn (fun t : ℝ => 1/t) (Set.Icc a b) :=
    continuousOn_const.div continuousOn_id (fun t ht => by change t≠0; linarith [ht.1])
  have hc := ((hdf.mul hlog).sub (hfc.mul hinv)).div (hlog.pow 2)
    (fun t ht => pow_ne_zero 2 (Real.log_pos (ha.trans_le ht.1)).ne')
  apply hc.congr
  intro t ht
  change deriv (fun t => f t / Real.log t) t =
    (deriv f t * Real.log t - f t * (1 / t)) / Real.log t ^ 2
  have hd := ((hf t ht).hasDerivAt.div (Real.hasDerivAt_log (by linarith [ht.1]))
    (Real.log_pos (ha.trans_le ht.1)).ne').deriv
  change deriv (fun z : ℝ => f z / Real.log z) t =
    (deriv f t * Real.log t - f t * t⁻¹) / Real.log t ^ 2 at hd
  simpa only [one_div] using hd
end
end JacobsthalFormal
end

/- Source: JacobsthalFormal.PrimeWeightedTailConstantsV215, EulerCellRH / JacobsthalFormal. -/
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
namespace JacobsthalFormal
noncomputable section

theorem primePowerUpperPrimes_complete :
    (Finset.range 48).filter Nat.Prime = primePowerUpperPrimes := by decide +kernel

theorem primePowerCorrection47_upper : primePowerCorrection 47 ≤ (737/1000:ℝ) := by
  have hsum : primePowerCorrection 47 ≤
      ∑ p ∈ primePowerUpperPrimes, ((primePowerLogLower p+1/1000000:ℚ):ℝ)/((p:ℝ)*((p:ℝ)-1)) := by
    unfold primePowerCorrection
    norm_num only [show 47+1=48 from rfl]
    rw [primePowerUpperPrimes_complete]
    apply Finset.sum_le_sum
    intro p hp
    have hpR : (1:ℝ) ≤ p := by exact_mod_cast (primePowerUpperPrimes_valid p hp).1.one_lt.le
    exact div_le_div_of_nonneg_right (primePowerLogUpper_ge hp)
      (mul_nonneg (by linarith) (by linarith))
  have hq : (∑ p ∈ primePowerUpperPrimes,
      (primePowerLogLower p+1/1000000)/((p:ℚ)*((p:ℚ)-1))) ≤ (737/1000:ℚ) := by decide +kernel
  have hr : (∑ p ∈ primePowerUpperPrimes,
      ((primePowerLogLower p+1/1000000:ℚ):ℝ)/((p:ℝ)*((p:ℝ)-1))) ≤ (737/1000:ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).2 hq
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add] using hh
  exact hsum.trans hr

theorem primePowerTailPotential47_upper : primePowerTailPotential 47 ≤ (5158888/47000000:ℝ) := by
  have h64 : Real.log 64 = 6*Real.log 2 := by
    have h := Real.log_pow (2:ℝ) 6
    norm_num at h
    exact h
  have h48 : Real.log 48 ≤ Real.log 64 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 := primePowerUpperLog2_bounds.2
  rw [h64] at h48
  unfold primePowerTailPotential
  norm_num
  linarith

/-- A simple numeric width; the tunable formula remains available and can be sharper. -/
theorem primeLogTailWidth47_upper : primeLogTailWidth 47 ≤ (151/100:ℝ) := by
  have hQ := primePowerCorrection47_upper
  have hF := primePowerTailPotential47_upper
  unfold primeLogTailWidth
  linarith
end
end JacobsthalFormal
end

/- Source: JacobsthalFormal.MertensInfiniteCorrectionV224, EulerCellRH / JacobsthalFormal. -/
section
/-!
The infinite Euler-product correction used in the unbounded Mertens argument.
No prime-harmonic error estimate, prime-distribution theorem, or finite cutoff
certificate is assumed. The constant defined below is specified by its convergent
series; no asymptotic characterization of the prime harmonic sum is asserted.
-/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
open Filter Set
noncomputable section

-- This elementary calculus proof is kept local to avoid importing the older
-- finite-certificate dependency chain through SieveLogRemainderV28.
private theorem log_factor_quadratic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -Real.log (1-x)-x ≤ x^2/(2*(1-x)) := by
  let f : ℝ → ℝ := fun t => t+t^2/(2*(1-t))+Real.log (1-t)
  have hc : ContinuousOn f (Icc 0 x) := by
    apply ContinuousOn.add
    · exact continuousOn_id.add ((continuousOn_id.pow 2).div
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun t ht => by have htx := ht.2; change t ≤ x at htx; change 2 * (1 - t) ≠ 0; nlinarith))
    · exact (continuousOn_const.sub continuousOn_id).log (fun t ht => by change 1 - t ≠ 0; have htx := ht.2; linarith)
  have hm : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hc
      (f' := fun t => t^2/(2*(1-t)^2))
    · intro t ht
      have ht' : t ∈ Icc 0 x := interior_subset ht
      have hn : 1-t ≠ 0 := by linarith [ht'.2]
      have hd := ((hasDerivAt_id t).add (((hasDerivAt_id t).pow 2).div
        (((hasDerivAt_id t).const_sub 1).const_mul 2) (mul_ne_zero (by norm_num) hn))).add
        (((hasDerivAt_id t).const_sub 1).log hn)
      convert hd.hasDerivWithinAt using 1
      · funext z
        rfl
      · simp only [id_eq, Pi.pow_apply]
        field_simp [hn] <;> ring
    · intro t _
      exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
  have h := hm (show (0:ℝ) ∈ Icc 0 x from ⟨le_rfl,hx0⟩)
    (show x ∈ Icc 0 x from ⟨hx0,le_rfl⟩) hx0
  dsimp [f] at h
  norm_num at h
  linarith


/-- The difference between a logarithmic Euler factor and its linear term,
extended by zero at nonprimes. -/
def mertensPrimeCorrection (p : ℕ) : ℝ :=
  if p.Prime then -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) else 0

theorem mertensPrimeCorrection_nonneg (p : ℕ) : 0 ≤ mertensPrimeCorrection p := by
  unfold mertensPrimeCorrection
  split_ifs with hp
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hx : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 - 1 / (p : ℝ) by linarith)
    linarith
  · exact le_rfl

/-- A summable majorant, valid at every integer at least two. -/
theorem mertensPrimeCorrection_le_telescoping {p : ℕ} (hp : 2 ≤ p) :
    mertensPrimeCorrection p ≤ 1 / (2 * ((p : ℝ) - 1)) - 1 / (2 * (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hx : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have he : (1 / (p : ℝ))^2 / (2 * (1 - 1 / (p : ℝ))) =
      1 / (2 * ((p : ℝ) - 1)) - 1 / (2 * (p : ℝ)) := by
    field_simp
    ring
  unfold mertensPrimeCorrection
  split_ifs
  · rw [← he]
    exact log_factor_quadratic (by positivity) hx
  · rw [← he]
    exact div_nonneg (sq_nonneg _) (by linarith)

/-- Every finite tail has an endpoint-sensitive telescoping bound. -/
theorem mertensPrimeCorrection_sum_tail {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    (∑ j ∈ Finset.range k, mertensPrimeCorrection (j + N)) ≤
      1 / (2 * ((N : ℝ) - 1)) - 1 / (2 * ((k + N : ℕ) - 1 : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hb := mertensPrimeCorrection_le_telescoping (show 2 ≤ k + N by omega)
    have he : (((k + 1 + N : ℕ) : ℝ) - 1) = (k + N : ℕ) := by push_cast; ring
    rw [he]
    linarith

/-- The correction series converges by a uniform bound on its nonnegative
partial sums; no analytic information about prime density is needed. -/
theorem mertensPrimeCorrection_summable : Summable mertensPrimeCorrection := by
  have ht : Summable (fun j : ℕ => mertensPrimeCorrection (j + 2)) := by
    apply summable_of_sum_range_le (fun j => mertensPrimeCorrection_nonneg (j + 2))
      (c := (1 / 2 : ℝ))
    intro k
    have h := mertensPrimeCorrection_sum_tail (by omega : 2 ≤ 2) k
    have hk : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
    have hn : 0 ≤ 1 / (2 * ((k + 2 : ℕ) - 1 : ℝ)) :=
      div_nonneg (by norm_num) (by linarith)
    have hb := h.trans (sub_le_self _ hn)
    norm_num at hb
    exact hb
  exact (summable_nat_add_iff 2).mp ht

/-- Explicit infinite tail bound, uniform in every integer cutoff. -/
theorem mertensPrimeCorrection_tsum_tail {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ (∑' j : ℕ, mertensPrimeCorrection (j + N)) ∧
    (∑' j : ℕ, mertensPrimeCorrection (j + N)) ≤ 1 / (2 * ((N : ℝ) - 1)) := by
  refine ⟨tsum_nonneg (fun j => mertensPrimeCorrection_nonneg (j + N)), ?_⟩
  apply Real.tsum_le_of_sum_range_le (fun j => mertensPrimeCorrection_nonneg (j + N))
  intro k
  have h := mertensPrimeCorrection_sum_tail hN k
  have hpos : 0 ≤ 1 / (2 * ((k + N : ℕ) - 1 : ℝ)) := by
    have hn : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + N by omega)
    exact div_nonneg (by norm_num) (by linarith)
  linarith

/-- The prime Mertens constant specified by the convergent correction series.
Identifying it with a prime-harmonic limit is a separate analytic theorem. -/
def mertensPrimeConstant : ℝ :=
  Real.eulerMascheroniConstant - ∑' p : ℕ, mertensPrimeCorrection p

/-- Actual Euler product over all primes less than the integer endpoint. -/
def mertensPrimeEulerPrefix (N : ℕ) : ℝ :=
  ∏ p ∈ Finset.range N, if p.Prime then (1 - 1 / (p : ℝ))⁻¹ else 1

def mertensPrimeHarmonicPrefix (N : ℕ) : ℝ :=
  ∑ p ∈ Finset.range N, supportPrimeReciprocal p

def mertensPrimeCorrectionTail (N : ℕ) : ℝ :=
  ∑' j : ℕ, mertensPrimeCorrection (j + N)

private theorem euler_factor_pos (p : ℕ) :
    0 < (if p.Prime then (1 - 1 / (p : ℝ))⁻¹ else 1) := by
  split_ifs with hp
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    apply inv_pos.mpr
    have h := (div_lt_one (show 0 < (p : ℝ) by linarith)).mpr hp1
    linarith
  · norm_num

theorem mertensPrimeEulerPrefix_pos (N : ℕ) : 0 < mertensPrimeEulerPrefix N := by
  exact Finset.prod_pos (fun p _ => euler_factor_pos p)

/-- Exact finite product identity before taking the infinite correction. -/
theorem mertensPrimeEulerPrefix_log (N : ℕ) :
    Real.log (mertensPrimeEulerPrefix N) = mertensPrimeHarmonicPrefix N +
      ∑ p ∈ Finset.range N, mertensPrimeCorrection p := by
  unfold mertensPrimeEulerPrefix mertensPrimeHarmonicPrefix
  rw [Real.log_prod (fun p _ => (euler_factor_pos p).ne'), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold supportPrimeReciprocal mertensPrimeCorrection
  split_ifs <;> simp [Real.log_inv]

/-- The convergent series gives an exact identity, not an assumed asymptotic
formula or a numerical approximation to the Mertens constant. -/
theorem mertensPrimeEulerPrefix_log_exact (N : ℕ) :
    Real.log (mertensPrimeEulerPrefix N) = mertensPrimeHarmonicPrefix N +
      Real.eulerMascheroniConstant - mertensPrimeConstant - mertensPrimeCorrectionTail N := by
  have h := mertensPrimeCorrection_summable.sum_add_tsum_nat_add N
  rw [mertensPrimeEulerPrefix_log]
  dsimp [mertensPrimeConstant, mertensPrimeCorrectionTail]
  linarith

/-- Strict real cutoff, including at prime endpoints. -/
def mertensPrimeEulerBelow (u : ℝ) : ℝ := mertensPrimeEulerPrefix ⌈u⌉₊
def mertensPrimeHarmonicBelow (u : ℝ) : ℝ := mertensPrimeHarmonicPrefix ⌈u⌉₊
def mertensPrimeErrorBelow (u : ℝ) : ℝ :=
  mertensPrimeHarmonicBelow u - (Real.log (Real.log u) + mertensPrimeConstant)

/-- Endpoint semantics: this product includes precisely the primes p < u. -/
theorem mertensPrimeEulerBelow_eq (u : ℝ) :
    mertensPrimeEulerBelow u =
      ∏ p ∈ (Finset.range (Nat.ceil u + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < u),
        (1 - 1 / (p : ℝ))⁻¹ := by
  unfold mertensPrimeEulerBelow mertensPrimeEulerPrefix
  rw [Finset.prod_filter, Finset.prod_range_succ]
  have hceil : ¬ ((⌈u⌉₊ : ℕ) : ℝ) < u := not_lt.mpr (Nat.le_ceil u)
  simp only [hceil, and_false, ite_false, mul_one]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : (p : ℝ) < u := Nat.lt_ceil.mp (Finset.mem_range.mp hp)
  simp only [hp', and_true]

/-- An explicit real tail estimate. It is stronger than the manuscript's
1 / (2 * (u - 2)) estimate and holds uniformly for u ≥ 2. -/
theorem mertensPrimeCorrectionTail_real {u : ℝ} (hu : 2 ≤ u) :
    0 ≤ mertensPrimeCorrectionTail ⌈u⌉₊ ∧
    mertensPrimeCorrectionTail ⌈u⌉₊ ≤ 1 / (2 * (u - 1)) := by
  have hc : u ≤ (⌈u⌉₊ : ℝ) := Nat.le_ceil u
  have hN : 2 ≤ ⌈u⌉₊ := by exact_mod_cast (hu.trans hc)
  have h := mertensPrimeCorrection_tsum_tail hN
  refine ⟨h.1, h.2.trans ?_⟩
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- The exact connection between the two analytic error terms at a strict
cutoff. The correction is nonnegative and has an unconditional tail bound. -/
theorem mertensPrime_error_identity (u : ℝ) :
    Real.log (mertensPrimeEulerBelow u) - (Real.log (Real.log u) +
      Real.eulerMascheroniConstant) = mertensPrimeErrorBelow u -
        mertensPrimeCorrectionTail ⌈u⌉₊ := by
  unfold mertensPrimeEulerBelow mertensPrimeErrorBelow mertensPrimeHarmonicBelow
  rw [mertensPrimeEulerPrefix_log_exact]
  ring

/-- Transfers a reciprocal-prime lower estimate to the Euler product, with
its precise, now-proved correction cost. The harmonic estimate remains explicit. -/
theorem mertensPrime_log_lower_of_harmonic {u ε : ℝ} (hu : 2 ≤ u)
    (hH : -ε ≤ mertensPrimeErrorBelow u) :
    Real.log (Real.log u) + Real.eulerMascheroniConstant - ε - 1 / (2 * (u - 1)) ≤
      Real.log (mertensPrimeEulerBelow u) := by
  have h := mertensPrime_error_identity u
  have ht := (mertensPrimeCorrectionTail_real hu).2
  linarith

/-- The upper transfer does not pay a correction cost. -/
theorem mertensPrime_log_upper_of_harmonic {u ε : ℝ} (hu : 2 ≤ u)
    (hH : mertensPrimeErrorBelow u ≤ ε) :
    Real.log (mertensPrimeEulerBelow u) ≤
      Real.log (Real.log u) + Real.eulerMascheroniConstant + ε := by
  have h := mertensPrime_error_identity u
  have ht := (mertensPrimeCorrectionTail_real hu).1
  linarith

/-- In particular, the strict inequality used by the manuscript holds at
every real cutoff greater than two, without an asymptotic prime hypothesis. -/
theorem mertensPrimeCorrectionTail_manuscript {u : ℝ} (hu : 2 < u) :
    mertensPrimeCorrectionTail ⌈u⌉₊ < 1 / (2 * (u - 2)) := by
  exact (mertensPrimeCorrectionTail_real hu.le).2.trans_lt
    (one_div_lt_one_div_of_lt (by linarith) (by linarith))

/-- Compatibility with the existing inclusive prime harmonic sum. -/
theorem mertensPrimeHarmonicPrefix_floor (u : ℝ) :
    mertensPrimeHarmonicPrefix (⌊u⌋₊ + 1) = supportPrimeHarmonic u := by
  unfold mertensPrimeHarmonicPrefix supportPrimeHarmonic supportCumulative
  congr 1
  ext p
  simp only [Finset.mem_range, Finset.mem_Icc]
  omega

/-- Compatibility with the existing prime-harmonic error interface. The
product here is inclusive, matching supportPrimeError exactly. -/
theorem mertensPrime_error_identity_inclusive (u : ℝ) :
    Real.log (mertensPrimeEulerPrefix (⌊u⌋₊ + 1)) -
      (Real.log (Real.log u) + Real.eulerMascheroniConstant) =
      supportPrimeError mertensPrimeConstant u - mertensPrimeCorrectionTail (⌊u⌋₊ + 1) := by
  rw [mertensPrimeEulerPrefix_log_exact, mertensPrimeHarmonicPrefix_floor]
  unfold supportPrimeError
  ring

/-- Multiplicative form needed by the unbounded Mertens ladder. -/
theorem mertensPrime_euler_lower_of_harmonic {u ε : ℝ} (hu : 2 ≤ u)
    (hH : -ε ≤ mertensPrimeErrorBelow u) :
    Real.exp Real.eulerMascheroniConstant * Real.log u *
      Real.exp (-(ε + 1 / (2 * (u - 1)))) ≤ mertensPrimeEulerBelow u := by
  have h := Real.exp_le_exp.mpr (mertensPrime_log_lower_of_harmonic hu hH)
  have hu1 : 1 < u := by linarith
  have he : Real.log (Real.log u) + Real.eulerMascheroniConstant - ε -
      1 / (2 * (u - 1)) = Real.eulerMascheroniConstant + Real.log (Real.log u) +
      (-(ε + 1 / (2 * (u - 1)))) := by ring
  rw [he, Real.exp_add, Real.exp_add, Real.exp_log (Real.log_pos hu1),
    Real.exp_log (show 0 < mertensPrimeEulerBelow u from mertensPrimeEulerPrefix_pos _)] at h
  exact h

theorem mertensPrime_euler_upper_of_harmonic {u ε : ℝ} (hu : 2 ≤ u)
    (hH : mertensPrimeErrorBelow u ≤ ε) :
    mertensPrimeEulerBelow u ≤
      Real.exp Real.eulerMascheroniConstant * Real.log u * Real.exp ε := by
  have h := Real.exp_le_exp.mpr (mertensPrime_log_upper_of_harmonic hu hH)
  have hu1 : 1 < u := by linarith
  rw [Real.exp_log (show 0 < mertensPrimeEulerBelow u from mertensPrimeEulerPrefix_pos _), Real.exp_add, Real.exp_add,
    Real.exp_log (Real.log_pos hu1)] at h
  simpa only [mul_comm (Real.log u)] using h

end
end JacobsthalFormal
end

/- Source: JacobsthalFormal.MertensHarmonicEndpointsV224, EulerCellRH / JacobsthalFormal. -/
section
/-!
Strict-cutoff prime harmonic sums as left limits of the existing inclusive
sum. This is an endpoint theorem, independent of any prime-distribution bound.
Analytic inequalities are transferred only when explicitly supplied.
-/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators Topology
open Filter Set
noncomputable section

/-- The strict error with an arbitrary constant, so it can use the existing
harmonic interfaces without changing the chosen constant. -/
def supportPrimeErrorBelow (B u : ℝ) : ℝ :=
  mertensPrimeHarmonicBelow u - (Real.log (Real.log u) + B)

theorem supportPrimeErrorBelow_mertens (u : ℝ) :
    supportPrimeErrorBelow mertensPrimeConstant u = mertensPrimeErrorBelow u := rfl

/-- Exact integer endpoint relation on the final cell before u. -/
theorem mertens_floor_succ_eq_ceil_on_left {u t : ℝ} (hu : 0 < u)
    (ht : ((⌈u⌉₊ - 1 : ℕ) : ℝ) ≤ t) (htu : t < u) :
    ⌊t⌋₊ + 1 = ⌈u⌉₊ := by
  have hN : 0 < ⌈u⌉₊ := Nat.lt_ceil.mpr (by simpa using hu)
  have ht0 : 0 ≤ t := (Nat.cast_nonneg _).trans ht
  have hlo : ⌈u⌉₊ - 1 ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht0).mpr ht
  have hhi : ⌊t⌋₊ < ⌈u⌉₊ := (Nat.floor_lt ht0).mpr (htu.trans_le (Nat.le_ceil u))
  omega

/-- On the last integer cell before u, the inclusive harmonic sum is exactly
the sum over primes strictly below u. The cell excludes u itself. -/
theorem supportPrimeHarmonic_eq_below_on_left {u t : ℝ} (hu : 0 < u)
    (ht : ((⌈u⌉₊ - 1 : ℕ) : ℝ) ≤ t) (htu : t < u) :
    supportPrimeHarmonic t = mertensPrimeHarmonicBelow u := by
  rw [← mertensPrimeHarmonicPrefix_floor, mertens_floor_succ_eq_ceil_on_left hu ht htu]
  rfl

/-- The left limit retains the strict cutoff even when u is prime. -/
theorem supportPrimeHarmonic_tendsto_left {u : ℝ} (hu : 0 < u) :
    Tendsto supportPrimeHarmonic (nhdsWithin u (Iio u)) (𝓝 (mertensPrimeHarmonicBelow u)) := by
  have hN : 0 < ⌈u⌉₊ := Nat.lt_ceil.mpr (by simpa using hu)
  have hm : ((⌈u⌉₊ - 1 : ℕ) : ℝ) < u := Nat.lt_ceil.mp (by omega)
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT hm] with t ht
  exact (supportPrimeHarmonic_eq_below_on_left hu ht.1.le ht.2).symm

theorem supportPrimeError_tendsto_left {B u : ℝ} (hu : 1 < u) :
    Tendsto (supportPrimeError B) (nhdsWithin u (Iio u)) (𝓝 (supportPrimeErrorBelow B u)) := by
  have hlog : ContinuousAt (fun t : ℝ => Real.log (Real.log t) + B) u :=
    ((Real.continuousAt_log (by linarith)).log (Real.log_pos hu).ne').add_const B
  exact (supportPrimeHarmonic_tendsto_left (by linarith)).sub
    (hlog.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio u)))

/-- Any continuous lower envelope survives passage to the strict endpoint.
The hypothesis concerns a genuine left neighborhood, not just the value at u. -/
theorem supportPrimeErrorBelow_lower_of_left {B a u : ℝ} {f : ℝ → ℝ}
    (hu : 1 < u) (hau : a < u) (hf : ContinuousAt f u)
    (h : ∀ t ∈ Ioo a u, f t ≤ supportPrimeError B t) :
    f u ≤ supportPrimeErrorBelow B u := by
  apply le_of_tendsto_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio u)))
    (supportPrimeError_tendsto_left hu)
  filter_upwards [Ioo_mem_nhdsLT hau] with t ht using h t ht

theorem supportPrimeErrorBelow_upper_of_left {B a u : ℝ} {f : ℝ → ℝ}
    (hu : 1 < u) (hau : a < u) (hf : ContinuousAt f u)
    (h : ∀ t ∈ Ioo a u, supportPrimeError B t ≤ f t) :
    supportPrimeErrorBelow B u ≤ f u := by
  apply le_of_tendsto_of_tendsto (supportPrimeError_tendsto_left hu)
    (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio u)))
  filter_upwards [Ioo_mem_nhdsLT hau] with t ht using h t ht

/-- A constant lower bound transfers without paying a spurious 1/u term. -/
theorem supportPrimeErrorBelow_lower_constant {B a u δ : ℝ}
    (hu : 1 < u) (hau : a < u)
    (h : ∀ t ∈ Ioo a u, -δ ≤ supportPrimeError B t) :
    -δ ≤ supportPrimeErrorBelow B u :=
  supportPrimeErrorBelow_lower_of_left hu hau continuousAt_const h

/-- The variable error a/log(u) used in the Mertens ladder transfers with
its exact value at u, rather than a fixed larger neighborhood budget. -/
theorem supportPrimeErrorBelow_lower_div_log {B a u A : ℝ}
    (hu : 1 < u) (hau : a < u)
    (h : ∀ t ∈ Ioo a u, -(A / Real.log t) ≤ supportPrimeError B t) :
    -(A / Real.log u) ≤ supportPrimeErrorBelow B u := by
  apply supportPrimeErrorBelow_lower_of_left hu hau _ h
  exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
    (Real.log_pos hu).ne').neg

/-- The strict sum never exceeds the inclusive sum at the same cutoff. -/
theorem mertensPrimeHarmonicBelow_le_inclusive (u : ℝ) :
    mertensPrimeHarmonicBelow u ≤ supportPrimeHarmonic u := by
  rw [← mertensPrimeHarmonicPrefix_floor]
  unfold mertensPrimeHarmonicBelow mertensPrimeHarmonicPrefix
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.ceil_le_floor_add_one u))
  intro p _ _
  unfold supportPrimeReciprocal
  split_ifs <;> positivity

/-- An upper bound may be read directly at u; no continuity of its envelope
is needed, including at the eta-plus breakpoint 286. -/
theorem supportPrimeErrorBelow_le_inclusive (B u : ℝ) :
    supportPrimeErrorBelow B u ≤ supportPrimeError B u := by
  exact sub_le_sub_right (mertensPrimeHarmonicBelow_le_inclusive u) _

/-- Euler factors are at least one, so prefix products are monotone. -/
theorem mertensPrimeEulerPrefix_mono : Monotone mertensPrimeEulerPrefix := by
  apply monotone_nat_of_le_succ
  intro p
  have hf : (1 : ℝ) ≤ (if p.Prime then (1 - 1 / (p : ℝ))⁻¹ else 1) := by
    split_ifs with hp
    · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hx : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
      exact (one_le_inv₀ (show 0 < 1 - 1 / (p : ℝ) by linarith)).mpr
        (by
          have h : 0 ≤ 1 / (p : ℝ) := by positivity
          linarith)
    · exact le_rfl
  have h := mul_le_mul_of_nonneg_left hf (mertensPrimeEulerPrefix_pos p).le
  simpa only [mertensPrimeEulerPrefix, Finset.prod_range_succ, mul_one] using h

/-- An inclusive Euler-product upper estimate is also a strict-cutoff upper
estimate at the same real endpoint. -/
theorem mertensPrimeEulerBelow_le_inclusive (u : ℝ) :
    mertensPrimeEulerBelow u ≤ mertensPrimeEulerPrefix (⌊u⌋₊ + 1) :=
  mertensPrimeEulerPrefix_mono (Nat.ceil_le_floor_add_one u)

/-- The product has the same exact left-cell endpoint relation as the sum. -/
theorem mertensPrimeEulerPrefix_tendsto_left {u : ℝ} (hu : 0 < u) :
    Tendsto (fun t : ℝ => mertensPrimeEulerPrefix (⌊t⌋₊ + 1))
      (nhdsWithin u (Iio u)) (𝓝 (mertensPrimeEulerBelow u)) := by
  have hN : 0 < ⌈u⌉₊ := Nat.lt_ceil.mpr (by simpa using hu)
  have hm : ((⌈u⌉₊ - 1 : ℕ) : ℝ) < u := Nat.lt_ceil.mp (by omega)
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT hm] with t ht
  rw [mertens_floor_succ_eq_ceil_on_left hu ht.1.le ht.2]
  rfl

/-- Inclusive product lower bounds with continuous envelopes also pass to
the strict endpoint without including the prime at that endpoint. -/
theorem mertensPrimeEulerBelow_lower_of_left {a u : ℝ} {f : ℝ → ℝ}
    (hu : 0 < u) (hau : a < u) (hf : ContinuousAt f u)
    (h : ∀ t ∈ Ioo a u, f t ≤ mertensPrimeEulerPrefix (⌊t⌋₊ + 1)) :
    f u ≤ mertensPrimeEulerBelow u := by
  apply le_of_tendsto_of_tendsto
    (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio u)))
    (mertensPrimeEulerPrefix_tendsto_left hu)
  filter_upwards [Ioo_mem_nhdsLT hau] with t ht using h t ht

end
end JacobsthalFormal
end

/- Source: JacobsthalFormal.MertensHarmonicOscillationV224, EulerCellRH / JacobsthalFormal. -/
section
/-! A two-sided elementary oscillation estimate for the centered prime harmonic
sum. All weighted-prime inputs are existing proved theorems. No global harmonic
error hypothesis, limit identification, or new finite cutoff is used. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral Set
open scoped BigOperators
noncomputable section

/-- Lower counterpart of the existing decreasing-weight Abel estimate. -/
theorem support_abel_lower_decreasing (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b δ ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hG : ∀ t ∈ Icc a b, DifferentiableAt ℝ G t)
    (hdf : ContinuousOn (deriv f) (Icc a b))
    (hdG : ContinuousOn (deriv G) (Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Icc a b, deriv f t ≤ 0)
    (hlower : ∀ t ∈ Icc a b, -δ ≤ supportCumulative c t-G t)
    (hupper : supportCumulative c a-G a ≤ ε) :
    (∫ t in a..b, f t*deriv G t) - (ε+δ)*f a ≤
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*c k := by
  have hGc : ContinuousOn G (Icc a b) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hdf.integrableOn_Icc
  have hEi := support_abel_error_integrable c hab hGc hdf
  have hmono := integral_mono_on hab hEi (hdfi.mul_const (-δ))
    (fun t ht => mul_le_mul_of_nonpos_left (hlower t ht) (hdec t ht))
  rw [intervalIntegral.integral_mul_const, integral_deriv_eq_sub
    (fun t ht => hf t (by simpa only [Set.uIcc_of_le hab] using ht)) hdfi] at hmono
  have hb := mul_le_mul_of_nonneg_left (hlower b ⟨hab,le_rfl⟩) hfb
  have ha' := mul_le_mul_of_nonneg_left hupper hfa
  rw [support_abel_error_identity c ha hab hf hG hdf hdG]
  nlinarith

/-- With both cumulative error bounds, the interval error has both signs. -/
theorem support_abel_abs_decreasing (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b δ ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hG : ∀ t ∈ Icc a b, DifferentiableAt ℝ G t)
    (hdf : ContinuousOn (deriv f) (Icc a b))
    (hdG : ContinuousOn (deriv G) (Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Icc a b, deriv f t ≤ 0)
    (hlower : ∀ t ∈ Icc a b, -δ ≤ supportCumulative c t-G t)
    (hupper : ∀ t ∈ Icc a b, supportCumulative c t-G t ≤ ε) :
    |(∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*c k) -
      (∫ t in a..b, f t*deriv G t)| ≤ (ε+δ)*f a := by
  have hL := support_abel_lower_decreasing c ha hab hf hG hdf hdG hfa hfb hdec
    hlower (hupper a ⟨le_rfl,hab⟩)
  have hU := support_abel_upper_decreasing c ha hab hf hG hdf hdG hfa hfb hdec
    hupper (hlower a ⟨le_rfl,hab⟩)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The reciprocal logarithm is the Abel test weight. -/
theorem mertens_inv_log_hasDeriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => 1/Real.log x) (-(1/(t*(Real.log t)^2))) t := by
  have ht0 : t ≠ 0 := by linarith
  have hL : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  convert (hasDerivAt_const t (1:ℝ)).div (Real.hasDerivAt_log ht0) hL using 1 <;> field_simp <;> ring

theorem mertens_inv_log_deriv_continuous {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (deriv (fun x : ℝ => 1/Real.log x)) (Icc a b) := by
  apply support_div_log_deriv_continuous ha
  · intro t _; exact differentiableAt_const 1
  · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc a b))

/-- Exact integral of the smooth main term. -/
theorem mertens_loglog_integral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, (1/Real.log t)*deriv Real.log t) =
      Real.log (Real.log b) - Real.log (Real.log a) := by
  have hf : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Real.log (Real.log x)+0) (1/(t*Real.log t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact support_loglog_hasDeriv (ha.trans_le ht.1)
  have hc : ContinuousOn (fun t : ℝ => 1/(t*Real.log t)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_id.log ?_)) ?_
    · intro t ht; change t ≠ 0; linarith [ht.1]
    · intro t ht; change t*Real.log t ≠ 0
      exact mul_ne_zero (by linarith [ht.1]) (Real.log_pos (ha.trans_le ht.1)).ne'
  have he : (fun t : ℝ => (1/Real.log t)*deriv Real.log t) =
      (fun t : ℝ => 1/(t*Real.log t)) := by
    funext t; rw [Real.deriv_log]; ring
  rw [he]
  simpa using integral_eq_sub_of_hasDerivAt hf hc.intervalIntegrable

private theorem cumulative_window (c : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    supportCumulative c b = supportCumulative c a + ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c k := by
  have hfloor := Nat.floor_le_floor hab
  have he : Finset.Icc 0 ⌊b⌋₊ = Finset.Icc 0 ⌊a⌋₊ ∪ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hd : Disjoint (Finset.Icc 0 ⌊a⌋₊) (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk hk'; omega
  unfold supportCumulative
  rw [he,Finset.sum_union hd]

/-- Centering removes the smooth log-log main term. -/
def mertensCenteredHarmonic (t : ℝ) : ℝ := supportPrimeHarmonic t - Real.log (Real.log t)

theorem mertensCenteredHarmonic_sub {a b : ℝ} (hab : a ≤ b) :
    mertensCenteredHarmonic b - mertensCenteredHarmonic a =
      (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (1/Real.log k)*primeLogWeight k) -
        (Real.log (Real.log b)-Real.log (Real.log a)) := by
  have he : (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (1/Real.log k)*primeLogWeight k) =
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, supportPrimeReciprocal k := by
    rw [← supportPrimeWeighted_logWeight_eq (f := fun _ => 1), supportPrimeWeighted_eq]
    simp
  rw [he]
  have h := cumulative_window supportPrimeReciprocal hab
  change supportPrimeHarmonic b = supportPrimeHarmonic a + _ at h
  unfold mertensCenteredHarmonic
  linarith

/-- Uniform two-sided interval control, with a tunable elementary constant. -/
theorem mertensCenteredHarmonic_oscillation {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} (ha : 36288 ≤ a) (hab : a ≤ b) :
    |mertensCenteredHarmonic b-mertensCenteredHarmonic a| ≤ primeLogTailWidth m / Real.log a := by
  have ha1 : 1 < a := by linarith
  have hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ (fun x => 1/Real.log x) t :=
    fun t ht => (mertens_inv_log_hasDeriv (ha1.trans_le ht.1)).differentiableAt
  have hG : ∀ t ∈ Icc a b, DifferentiableAt ℝ Real.log t :=
    fun t ht => (Real.hasDerivAt_log (by linarith [ht.1])).differentiableAt
  have hdG : ContinuousOn (deriv Real.log) (Icc a b) := by
    have hc : ContinuousOn (fun t : ℝ => 1/t) (Icc a b) :=
      continuousOn_const.div continuousOn_id (fun t ht => by change t ≠ 0; linarith [ht.1])
    apply hc.congr
    intro t ht
    simpa only [one_div] using (Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).deriv
  have hdec : ∀ t ∈ Icc a b, deriv (fun x : ℝ => 1/Real.log x) t ≤ 0 := by
    intro t ht
    rw [(mertens_inv_log_hasDeriv (ha1.trans_le ht.1)).deriv]
    exact neg_nonpos.mpr (div_nonneg (by norm_num)
      (mul_nonneg (by linarith [ht.1]) (sq_nonneg _)))
  have h := support_abel_abs_decreasing primeLogWeight (G := Real.log)
    (δ := 1+(primePowerCorrection m+primePowerTailPotential m)) (ε := -(337/1000))
    (by linarith) hab hf hG (mertens_inv_log_deriv_continuous ha1) hdG
    (div_nonneg (by norm_num) (Real.log_pos ha1).le)
    (div_nonneg (by norm_num) (Real.log_pos (ha1.trans_le hab)).le) hdec
    (fun t ht => by have h := primeLogWeight_cumulative_lower hm (show 1 ≤ t by linarith [ht.1]); linarith)
    (fun t ht => by have h := primeLogWeight_cumulative_upper (ha.trans ht.1); linarith)
  rw [mertens_loglog_integral ha1 hab, ← mertensCenteredHarmonic_sub hab] at h
  convert h using 1
  dsimp [primeLogTailWidth]
  ring

/-- An explicit vanishing oscillation bound, valid for all real endpoints. -/
theorem mertensCenteredHarmonic_oscillation_numeric {a b : ℝ}
    (ha : 36288 ≤ a) (hab : a ≤ b) :
    |mertensCenteredHarmonic b-mertensCenteredHarmonic a| ≤ (151/100)/Real.log a :=
  (mertensCenteredHarmonic_oscillation (m := 47) (by norm_num) ha hab).trans
    (div_le_div_of_nonneg_right primeLogTailWidth47_upper (Real.log_nonneg (by linarith)))

end
end JacobsthalFormal
end


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Turán's elementary second-moment bound for `ω(n)`.
    There exists `x₀ ≥ 3` such that for all `x ≥ x₀`,
    `∑_{n ≤ x} (ω(n) - log(log x))² ≤ C * x * log(log x)`. -/
def B22HardyRamanujanNormalOrderVarBound (C : ℝ) : Prop :=
  ∃ x0 : ℝ, 3 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
    (∑ n ∈ Finset.Icc 1 (Nat.floor x),
      ((n.primeFactors.card : ℝ) - Real.log (Real.log x)) ^ 2) ≤
      C * x * Real.log (Real.log x)

end SharpBounds

namespace SharpBounds

-- The moment expansion below is adapted from albenweeks, CrowdSharp record 31750.
open Finset ArithmeticFunction Real

private noncomputable def recipPrime (n : ℕ) : ℝ := if n.Prime then (n:ℝ)⁻¹ else 0
private noncomputable def cumRecip (N : ℕ) := ∑ n ∈ range (N+1), recipPrime n

private theorem sumOnes {α : Type*} (s : Finset α) : (∑ _ ∈ s, (1:ℕ)) = s.card := by simp

private theorem multiples_card (N p : ℕ) (hp : 0 < p) :
    ((Finset.Icc 1 N).filter (fun n => p ∣ n)).card = N/p := by
  have hset : (Finset.Icc 1 (N/p)).image (fun a => p*a) =
      (Finset.Icc 1 N).filter (fun n => p ∣ n) := by
    ext n
    constructor
    · rintro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
      have hpos : 0 < p*a := Nat.mul_pos hp ha₁
      have hle : p*a ≤ N := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp ha₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos,hle⟩,⟨a,rfl⟩⟩
    · intro h
      obtain ⟨hn,⟨a,rfl⟩⟩ := Finset.mem_filter.mp h
      obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
      have ha₁ : 1 ≤ a := by
        by_contra! ha
        have he : a=0 := by omega
        simp [he] at hn₁
      have ha₂ : a ≤ N/p := (Nat.le_div_iff_mul_le hp).2 (by simpa only [Nat.mul_comm] using hn₂)
      exact Finset.mem_image.mpr ⟨a,Finset.mem_Icc.mpr ⟨ha₁,ha₂⟩,rfl⟩
  rw [← hset,Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hp h)]
  simp only [Nat.card_Icc,Nat.add_sub_cancel]

private theorem omega_first_moment (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, n.primeFactors.card) =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, N / p := by
  let S := (Finset.Icc 1 N).filter Nat.Prime
  have factors (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      n.primeFactors = S.filter (fun p => p ∣ n) := by
    obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    ext p
    constructor
    · intro he
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp he
      have hpN := (Nat.le_of_dvd hn₁ hd).trans hn₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le,hpN⟩,hp⟩,hd⟩
    · intro he
      obtain ⟨hs,hd⟩ := Finset.mem_filter.mp he
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hs).2,hd,hn0⟩
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ S, if p ∣ n then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [factors n hn,← sumOnes,Finset.sum_filter]
    _ = ∑ p ∈ S, ∑ n ∈ Finset.Icc 1 N, if p ∣ n then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter,sumOnes]
      exact multiples_card N p ((Finset.mem_filter.mp hp).2.pos)


private def tkPrimes (N : ℕ) := (Icc 1 N).filter Nat.Prime
private noncomputable def tkMu (N : ℕ) : ℝ := ∑ p ∈ tkPrimes N, (p : ℝ)⁻¹
private noncomputable def tkDiag (N : ℕ) : ℝ := ∑ p ∈ tkPrimes N, ((p : ℝ)⁻¹)^2
private noncomputable def tkVar (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, ((n.primeFactors.card : ℝ)-tkMu N)^2

private theorem tkMu_eq (N : ℕ) : tkMu N = cumRecip N := by
  unfold tkMu tkPrimes cumRecip
  have h : (Icc 1 N).filter Nat.Prime = (range (N+1)).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_Icc, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.one_le,h.1⟩,h.2⟩⟩
  rw [h, sum_filter]
  rfl

private theorem tkMu_nonneg (N : ℕ) : 0 ≤ tkMu N :=
  sum_nonneg fun _ _ => by positivity

private theorem tkMu_mono : Monotone tkMu := by
  intro a b hab
  unfold tkMu tkPrimes
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Icc_subset_Icc_right hab))
    (fun _ _ _ => by positivity)

private theorem tk_factors {N n : ℕ} (hn : n ∈ Icc 1 N) :
    n.primeFactors = (tkPrimes N).filter (fun p => p ∣ n) := by
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  have hn0 : n ≠ 0 := by omega
  ext p
  simp only [tkPrimes, mem_filter, mem_Icc, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp,hd,_⟩
    exact ⟨⟨⟨hp.one_le, (Nat.le_of_dvd hn1 hd).trans hn2⟩, hp⟩,hd⟩
  · exact fun h => ⟨h.1.2,h.2,hn0⟩

private theorem tk_factor_sum {N n : ℕ} (hn : n ∈ Icc 1 N) :
    (n.primeFactors.card : ℝ) = ∑ p ∈ tkPrimes N, if p ∣ n then 1 else 0 := by
  rw [tk_factors hn, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private theorem tk_first_lower (N : ℕ) :
    (N : ℝ) * tkMu N - (tkPrimes N).card ≤
      ∑ n ∈ Icc 1 N, (n.primeFactors.card : ℝ) := by
  have h : (∑ n ∈ Icc 1 N, (n.primeFactors.card : ℝ)) =
      ∑ p ∈ tkPrimes N, ((N/p : ℕ) : ℝ) := by exact_mod_cast omega_first_moment N
  have hc : (∑ _ ∈ tkPrimes N, (1:ℝ)) = (tkPrimes N).card := by
    rw [sum_const, nsmul_eq_mul, mul_one]
  rw [h, tkMu, mul_sum, ← hc, ← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  have hprime := (mem_filter.mp hp).2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hp' : N < (N/p+1)*p := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N/p) p]
    have hdiv := Nat.div_add_mod N p
    have hmod := Nat.mod_lt N hprime.pos
    omega
  have hh : (N:ℝ)/p ≤ ((N/p : ℕ):ℝ)+1 := by
    apply (div_le_iff₀ hp0).mpr
    exact_mod_cast hp'.le
  rw [← div_eq_mul_inv]
  norm_num
  linarith only [hh]

private theorem tk_second_upper (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n.primeFactors.card : ℝ)^2) ≤
      (N:ℝ) * ((tkMu N)^2 + tkMu N - tkDiag N) := by
  classical
  let S := tkPrimes N
  have hcount (p q : ℕ) (hp : p ∈ S) (hq : q ∈ S) :
      (∑ n ∈ Icc 1 N, if p ∣ n ∧ q ∣ n then (1:ℝ) else 0) ≤
        N * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹ +
          (if p=q then (p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2 else 0)) := by
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp'.pos
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    by_cases he : p=q
    · subst q
      simp only [and_self, ite_true]
      rw [show (p:ℝ)⁻¹ * (p:ℝ)⁻¹ + ((p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2) =
        (p:ℝ)⁻¹ by ring]
      rw [multiples_card N p hp'.pos, ← div_eq_mul_inv]
      apply (le_div_iff₀ hp0).mpr
      exact_mod_cast Nat.div_mul_le_self N p
    · have hpp : ∀ n : ℕ, p ∣ n ∧ q ∣ n ↔ p*q ∣ n := by
        intro n
        exact ⟨fun h => Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp' hq').mpr he) h.1 h.2,
          fun h => ⟨dvd_trans (dvd_mul_right p q) h,dvd_trans (dvd_mul_left q p) h⟩⟩
      simp only [hpp, ite_eq_right he, add_zero]
      rw [multiples_card N (p*q) (Nat.mul_pos hp'.pos hq'.pos), ← mul_inv, ← div_eq_mul_inv]
      have hpq : (0 : ℝ) < (p:ℝ) * (q:ℝ) := by exact_mod_cast Nat.mul_pos hp'.pos hq'.pos
      apply (le_div_iff₀ hpq).mpr
      exact_mod_cast Nat.div_mul_le_self N (p*q)
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ p ∈ S, ∑ q ∈ S,
        if p ∣ n ∧ q ∣ n then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [tk_factor_sum hn, pow_two, sum_mul]
      apply sum_congr rfl
      intro p _
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [hp,hq]
    _ = ∑ p ∈ S, ∑ q ∈ S, ∑ n ∈ Icc 1 N,
        if p ∣ n ∧ q ∣ n then (1:ℝ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ p ∈ S, ∑ q ∈ S,
          N * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹ +
            (if p=q then (p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2 else 0)) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => hcount p q hp hq
    _ = _ := by
      have hsplit (p : ℕ) (hp : p ∈ S) :
          (∑ q ∈ S, if p=q then (p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2 else 0) =
            (p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2 := by
        rw [Finset.sum_ite_eq, ite_eq_left hp]
      have ha : (∑ p ∈ S, ∑ q ∈ S, (p : ℝ)⁻¹ * (q : ℝ)⁻¹) = (tkMu N)^2 := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two, tkMu, S]
      have hb : (∑ p ∈ S, ∑ q ∈ S, if p=q then (p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2 else 0) =
          tkMu N - tkDiag N := by
        rw [show (∑ p ∈ S, ∑ q ∈ S, if p=q then (p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2 else 0) =
          ∑ p ∈ S, ((p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2) from sum_congr rfl hsplit,
          Finset.sum_sub_distrib]
        rfl
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [← Finset.mul_sum] at ha
      rw [ha, hb]
      ring


private theorem tk_main_estimate (N : ℕ) :
    tkVar N ≤ (N:ℝ)*tkMu N + 2*tkMu N*(tkPrimes N).card - N*tkDiag N := by
  have hx : (∑ _ ∈ Icc 1 N, tkMu N ^ 2) = N * tkMu N ^ 2 := by
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
    norm_num
  have he : tkVar N =
      (∑ n ∈ Icc 1 N, (n.primeFactors.card : ℝ)^2) -
      2 * tkMu N * (∑ n ∈ Icc 1 N, (n.primeFactors.card : ℝ)) + N * tkMu N ^ 2 := by
    unfold tkVar
    rw [← hx, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he]
  have hfirst := mul_le_mul_of_nonneg_left (tk_first_lower N)
    (show (0:ℝ) ≤ 2 * tkMu N by positivity [tkMu_nonneg N])
  nlinarith only [hfirst, tk_second_upper N]



open Filter JacobsthalFormal

private theorem tkMu_floor (x : ℝ) : tkMu ⌊x⌋₊ = supportPrimeHarmonic x := by
  rw [tkMu_eq,cumRecip,supportPrimeHarmonic,supportCumulative,Nat.range_succ_eq_Icc_zero]
  apply Finset.sum_congr rfl
  intro p _
  simp only [recipPrime,supportPrimeReciprocal,one_div]

private theorem tkPrimeCard (n : ℕ) : (tkPrimes n).card = Nat.primeCounting n := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  simp only [tkPrimes,Finset.mem_filter,Finset.mem_Icc,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.one_le,h.1⟩,h.2⟩⟩

private theorem eventuallySmallPrimeDensity :
    ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x/20000000 := by
  obtain ⟨K,hK⟩ := Asymptotics.isBigO_iff.mp Nat.isEquivalent_primeCounting.isBigO
  filter_upwards [hK,Real.tendsto_log_atTop.eventually_ge_atTop (20000000*K),
    eventually_gt_atTop (1:ℝ)] with x h hlog hx
  have h₀ : 0 ≤ x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg h₀ hl.le)] at h
  calc
    _ ≤ K*(x/Real.log x) := h
    _ = (K/Real.log x)*x := by ring
    _ ≤ (1/20000000:ℝ)*x :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hl).mpr (by linarith)) h₀
    _ = _ := by ring

theorem target_bound : B22HardyRamanujanNormalOrderVarBound (1000001/1000000:ℝ) := by
  let D := |mertensCenteredHarmonic 36288|+(151/100)/Real.log 36288
  let T := max (1:ℝ) (max (10000000*D) (100000010000000*D^2))
  obtain ⟨X,hX⟩ := eventually_atTop.1 eventuallySmallPrimeDensity
  refine ⟨max 36288 (max X (Real.exp (Real.exp T))),by
    exact (by norm_num : (3:ℝ)≤36288).trans (le_max_left _ _),?_⟩
  intro x hx
  have hx0 : 36288≤x := (le_max_left _ _).trans hx
  have hxX : X≤x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxT : Real.exp (Real.exp T) ≤ x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hxnon : 0≤x := by linarith
  let N := Nat.floor x
  let A := tkMu N
  let L := Real.log (Real.log x)
  have hN : (N:ℝ)≤x := Nat.floor_le hxnon
  have hL : T ≤ L := by
    have hE : Real.exp T ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos (Real.exp T)) hxT
      rwa [Real.log_exp] at h
    have h := Real.log_le_log (Real.exp_pos T) hE
    rwa [Real.log_exp] at h
  have hL0 : 0≤L := (by norm_num : (0:ℝ)≤1).trans ((le_max_left _ _).trans hL)
  have hDlarge : 10000000*D ≤ L :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hD2large : 100000010000000*D^2 ≤ L :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hshift : |A-L| ≤ D := by
    change |tkMu ⌊x⌋₊ - Real.log (Real.log x)| ≤ D
    rw [tkMu_floor]
    change |mertensCenteredHarmonic x| ≤ D
    calc
      _ ≤ |mertensCenteredHarmonic x-mertensCenteredHarmonic 36288|+
          |mertensCenteredHarmonic 36288| := by
        simpa only [sub_add_cancel] using abs_add_le
          (mertensCenteredHarmonic x-mertensCenteredHarmonic 36288)
          (mertensCenteredHarmonic 36288)
      _ ≤ _ := by
        dsimp [D]
        linarith only [mertensCenteredHarmonic_oscillation_numeric (le_rfl : (36288:ℝ)≤36288) hx0]
  have hA0 : 0≤A := tkMu_nonneg N
  have hA : A ≤ (10000001/10000000:ℝ)*L := by
    linarith only [(abs_le.mp hshift).2,hDlarge]
  have hd2 : (A-L)^2 ≤ D^2 := by
    rw [← sq_abs (A-L)]
    exact pow_le_pow_left₀ (abs_nonneg _) hshift _
  have hcount : ((tkPrimes N).card : ℝ) ≤ x/20000000 := by
    rw [tkPrimeCard]
    exact hX x hxX
  have hvar : tkVar N ≤ (10000001/10000000:ℝ)*x*A := by
    have hd : 0 ≤ tkDiag N := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hdiag := mul_nonneg (Nat.cast_nonneg N) hd
    have hleft := mul_le_mul_of_nonneg_right hN hA0
    have hright := mul_le_mul_of_nonneg_left hcount (show 0≤2*A by positivity)
    change tkVar N ≤ _
    nlinarith only [tk_main_estimate N,hdiag,hleft,hright]
  have hsum :
      (∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card:ℝ)-L)^2) ≤
        (10000001/10000000:ℝ)*tkVar N + (N:ℝ)*((10000001:ℝ)*D^2) := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 N,
          ((10000001/10000000:ℝ)*((n.primeFactors.card:ℝ)-A)^2+(10000001:ℝ)*D^2) := by
        apply Finset.sum_le_sum
        intro n _
        have ht := sq_nonneg (((n.primeFactors.card:ℝ)-A) - 10000000*(A-L))
        nlinarith only [ht,hd2]
      _ = _ := by
        simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
          nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,tkVar,A]
        ring
  change (∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card:ℝ)-L)^2) ≤ (1000001/1000000:ℝ)*x*L
  apply hsum.trans
  have hv := hvar.trans
    (mul_le_mul_of_nonneg_left hA (show 0≤(10000001/10000000:ℝ)*x by positivity))
  have hδ : (10000001:ℝ)*D^2 ≤ (1/10000000:ℝ)*L := by linarith only [hD2large]
  have hd := (mul_le_mul_of_nonneg_right hN (show 0≤(10000001:ℝ)*D^2 by positivity)).trans
    (mul_le_mul_of_nonneg_left hδ hxnon)
  have hv' := mul_le_mul_of_nonneg_left hv (show 0≤(10000001/10000000:ℝ) by norm_num)
  nlinarith only [hd,hv',mul_nonneg hxnon hL0]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
