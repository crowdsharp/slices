import TwinBrunSieve.FiveRoughPrimePowers
import Mathlib.Analysis.PSeries

namespace TwinBrunSieve
open scoped BigOperators
open Finset

noncomputable def kernelAbsWeight (a : ℝ) (n : ℕ) : ℝ :=
  |(fiveRoughKernel n : ℝ)| * (n : ℝ)^a

theorem kernelAbsWeight_nonneg (a : ℝ) (n : ℕ) : 0 ≤ kernelAbsWeight a n :=
  mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem kernelAbsWeight_zero (a : ℝ) : kernelAbsWeight a 0 = 0 := by
  simp [kernelAbsWeight]

theorem kernelAbsWeight_one (a : ℝ) : kernelAbsWeight a 1 = 1 := by
  simp [kernelAbsWeight,fiveRoughKernel_multiplicative.map_one]

theorem kernelAbsWeight_mul (a : ℝ) {m n : ℕ} (h : Nat.Coprime m n) :
    kernelAbsWeight a (m*n) = kernelAbsWeight a m * kernelAbsWeight a n := by
  simp only [kernelAbsWeight, fiveRoughKernel_multiplicative.map_mul_of_coprime h,
    Rat.cast_mul, Nat.cast_mul, abs_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

theorem kernelAbsWeight_prime_ge_four (a : ℝ) {p k : ℕ} (hp : p.Prime) (hk : 4 ≤ k) :
    kernelAbsWeight a (p^k) = 0 := by
  simp [kernelAbsWeight,fiveRoughKernel_prime_ge_four hp hk]

theorem kernelAbsWeight_local_hasSum (a : ℝ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => kernelAbsWeight a (p^k))
      (1+kernelAbsWeight a p+kernelAbsWeight a (p^2)+kernelAbsWeight a (p^3)) := by
  have hs := hasSum_sum_of_ne_finset_zero (s := Finset.range 4)
    (fun k hk => kernelAbsWeight_prime_ge_four a hp (by simpa only [Finset.mem_range,not_lt] using hk))
  simpa [Finset.sum_range_succ,kernelAbsWeight_one,add_assoc] using hs

theorem kernelAbsWeight_local_norm_summable (a : ℝ) {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => ‖kernelAbsWeight a (p^k)‖) := by
  simpa only [Real.norm_eq_abs,abs_of_nonneg (kernelAbsWeight_nonneg a _)] using
    (kernelAbsWeight_local_hasSum a hp).summable

/-- Uniform coefficient bounds also cover the exceptional primes 2 and 3. -/
theorem kernel_prime_power_abs_bounds {p : ℕ} (hp : p.Prime) :
    |(fiveRoughKernel p : ℝ)| ≤ 8/(p : ℝ)^2 ∧
    |(fiveRoughKernel (p^2) : ℝ)| ≤ 6/(p : ℝ)^2 ∧
    |(fiveRoughKernel (p^3) : ℝ)| ≤ 4/(p : ℝ)^3 := by
  by_cases h2 : p=2
  · subst p
    rcases fiveRoughKernel_two_coefficients with ⟨h1,h2,h3⟩
    norm_num [h1,h2,h3,abs_div]
  by_cases h3 : p=3
  · subst p
    rcases fiveRoughKernel_three_coefficients with ⟨h1,h2,h3⟩
    norm_num [h1,h2,h3,abs_div]
  have h5 : 5 ≤ p := by
    have hp2 := hp.two_le
    have ho := hp.eq_two_or_odd.resolve_left h2
    omega
  have h5r : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hp0 : (0 : ℝ) < p := by positivity
  have hp2 : (0 : ℝ) < (p : ℝ)-2 := by linarith
  rcases fiveRoughKernel_large_prime_coefficients hp h5 with ⟨h1,h2,h3⟩
  have he1 := congrArg (fun x : ℚ => (x : ℝ)) h1
  have he2 := congrArg (fun x : ℚ => (x : ℝ)) h2
  have he3 := congrArg (fun x : ℚ => (x : ℝ)) h3
  push_cast at he1 he2 he3
  rw [he1,he2,he3]
  rw [abs_of_pos (by positivity : (0 : ℝ) < 4/((p : ℝ)*((p : ℝ)-2))),
    abs_of_neg (div_neg_of_neg_of_pos (by linarith) (by positivity) : -(3*(p : ℝ)+2)/((p : ℝ)^2*((p : ℝ)-2)) < 0),
    abs_of_pos (by positivity : (0 : ℝ) < 2/((p : ℝ)^2*((p : ℝ)-2)))]
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ p by positivity) (show (0 : ℝ) ≤ p-4 by linarith)]
  constructor
  · rw [neg_div,neg_neg]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (sq_nonneg (p : ℝ)) (show (0 : ℝ) ≤ 3*p-14 by linarith)]
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (sq_nonneg (p : ℝ)) (show (0 : ℝ) ≤ p-4 by linarith)]

theorem div_pow_mul_rpow {x : ℝ} (hx : 0 < x) (c a : ℝ) (k e : ℕ) :
    (c/x^e)*(x^k)^a = c*x^((k : ℝ)*a-(e : ℝ)) := by
  rw [Real.rpow_sub hx,Real.rpow_natCast,Real.rpow_natCast_mul hx.le]
  ring

theorem kernelAbsWeight_bound_of_coefficient {p k e : ℕ} (hp : p.Prime) (a c : ℝ)
    (hb : |(fiveRoughKernel (p^k) : ℝ)| ≤ c/(p : ℝ)^e) :
    kernelAbsWeight a (p^k) ≤ c*(p : ℝ)^((k : ℝ)*a-(e : ℝ)) := by
  unfold kernelAbsWeight
  rw [Nat.cast_pow]
  calc
    _ ≤ (c/(p : ℝ)^e)*((p : ℝ)^k)^a :=
      mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (by positivity) _)
    _ = _ := div_pow_mul_rpow (by exact_mod_cast hp.pos) c a k e

noncomputable def kernelPrimeMajorant (a : ℝ) (n : ℕ) : ℝ :=
  8*(n : ℝ)^(a-2)+6*(n : ℝ)^(2*a-2)+4*(n : ℝ)^(3*a-3)

theorem kernelPrimeMajorant_nonneg (a : ℝ) (n : ℕ) : 0 ≤ kernelPrimeMajorant a n := by
  unfold kernelPrimeMajorant
  positivity

theorem kernelPrimeMajorant_summable {a : ℝ} (ha : a < 1/2) :
    Summable (kernelPrimeMajorant a) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ)^(a-2)) := Real.summable_nat_rpow.mpr (by linarith)
  have h2 : Summable (fun n : ℕ => (n : ℝ)^(2*a-2)) := Real.summable_nat_rpow.mpr (by linarith)
  have h3 : Summable (fun n : ℕ => (n : ℝ)^(3*a-3)) := Real.summable_nat_rpow.mpr (by linarith)
  exact ((h1.mul_left 8).add (h2.mul_left 6)).add (h3.mul_left 4)

theorem kernelAbsWeight_local_bound (a : ℝ) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, kernelAbsWeight a (p^k)) ≤ 1+kernelPrimeMajorant a p := by
  rw [(kernelAbsWeight_local_hasSum a hp).tsum_eq]
  rcases kernel_prime_power_abs_bounds hp with ⟨h1,h2,h3⟩
  have hb1 := kernelAbsWeight_bound_of_coefficient (k:=1) (e:=2) hp a 8 (by simpa using h1)
  have hb2 := kernelAbsWeight_bound_of_coefficient (k:=2) (e:=2) hp a 6 h2
  have hb3 := kernelAbsWeight_bound_of_coefficient (k:=3) (e:=3) hp a 4 h3
  norm_num only [Nat.cast_one,Nat.cast_ofNat,one_mul,pow_one] at hb1 hb2 hb3
  unfold kernelPrimeMajorant
  linarith

end TwinBrunSieve
