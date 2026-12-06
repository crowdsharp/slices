import BrunTitchmarsh.JBaseConstant
import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt

/-! A dual-number Euler product evaluates the logarithmic moment without
assuming any termwise differentiation theorem. -/
namespace BrunTitchmarsh
open Finset Filter Topology

noncomputable def jBaseJet (n : ℕ) : TrivSqZeroExt ℝ ℝ :=
  (jBaseWeight n / (n : ℝ), jBaseWeight n / (n : ℝ) * Real.log n)

noncomputable def oneJet (b : ℝ) : TrivSqZeroExt ℝ ℝ := (1, b)

theorem jBaseJet_zero : jBaseJet 0 = 0 := by
  apply TrivSqZeroExt.ext <;> simp [jBaseJet]

theorem jBaseJet_one : jBaseJet 1 = 1 := by
  apply TrivSqZeroExt.ext <;> simp [jBaseJet, jBaseWeight_one]

theorem jBaseJet_mul {m n : ℕ} (hc : m.Coprime n) :
    jBaseJet (m * n) = jBaseJet m * jBaseJet n := by
  by_cases hm : m = 0
  · simp [hm, jBaseJet_zero]
  by_cases hn : n = 0
  · simp [hn, jBaseJet_zero]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul]
    simp only [jBaseJet, TrivSqZeroExt.fst_mk,
      jBaseWeight_multiplicative.map_mul_of_coprime hc, Nat.cast_mul, mul_div_mul_comm]
  · rw [TrivSqZeroExt.snd_mul]
    simp only [jBaseJet, TrivSqZeroExt.snd_mk, TrivSqZeroExt.fst_mk,
      jBaseWeight_multiplicative.map_mul_of_coprime hc, Nat.cast_mul,
      Real.log_mul hm0 hn0, op_smul_eq_smul, smul_eq_mul]
    ring

theorem jBaseJet_norm_summable : Summable (fun n : ℕ => ‖jBaseJet n‖) := by
  simp_rw [TrivSqZeroExt.norm_def]
  simpa only [jBaseJet, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk] using
    jBaseWeight_div_summable.norm.add jBaseWeight_log_summable.norm

theorem jBaseWeight_log_hasSum_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => jBaseWeight (p ^ k) / (p ^ k : ℕ) * Real.log (p ^ k : ℕ))
      (-Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
  have h := hasSum_of_three_terms
    (f := fun k => jBaseWeight (p ^ k) / (p ^ k : ℕ) * Real.log (p ^ k : ℕ))
    (fun k => by rw [jBaseWeight_prime_high p k hp, zero_div, zero_mul])
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  convert h using 1
  simp only [pow_zero, pow_one, jBaseWeight_one, Nat.cast_one, div_one, Real.log_one, mul_zero,
    zero_add, jBaseWeight_prime p hp, jBaseWeight_prime_sq p hp, Nat.cast_pow, Real.log_pow]
  field_simp
  ring

theorem jBaseJet_hasSum_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => jBaseJet (p ^ k))
      (oneJet (-Real.log p / ((p : ℝ) * ((p : ℝ) - 1)))) := by
  have h := (TrivSqZeroExt.hasSum_inl ℝ (jBaseWeight_hasSum_div_prime hp)).add
    (TrivSqZeroExt.hasSum_inr ℝ (jBaseWeight_log_hasSum_prime hp))
  convert h using 1
  · funext k
    apply TrivSqZeroExt.ext <;> simp [jBaseJet]
  · apply TrivSqZeroExt.ext <;> simp [oneJet]

theorem jBaseJet_eulerProduct :
    HasProd (fun p : Nat.Primes =>
      oneJet (-Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1))))
      (∑' n : ℕ, jBaseJet n) := by
  have h := EulerProduct.eulerProduct_hasProd jBaseJet_one (fun {m n} hc => jBaseJet_mul hc)
    jBaseJet_norm_summable jBaseJet_zero
  convert h using 1
  funext p
  exact (jBaseJet_hasSum_prime p.property).tsum_eq.symm

/-- Products with first coordinate one add their second coordinates exactly. -/
theorem prod_one_jet {ι : Type*} (s : Finset ι) (b : ι → ℝ) :
    (∏ i ∈ s, oneJet (b i)) = oneJet (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; rfl
  | @insert a s ha ih =>
    rw [prod_insert ha, ih, sum_insert ha]
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul]
      simp [oneJet]
    · rw [TrivSqZeroExt.snd_mul]
      simp [op_smul_eq_smul, oneJet, add_comm]

theorem jBaseJet_tsum_snd :
    (∑' n : ℕ, jBaseJet n).snd = ∑' n : ℕ, jBaseWeight n / (n : ℝ) * Real.log n := by
  have h := TrivSqZeroExt.hasSum_snd ℝ jBaseJet_norm_summable.of_norm.hasSum
  exact h.tsum_eq.symm

theorem prime_log_hasSum_neg_moment :
    HasSum (fun p : Nat.Primes => -Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1)))
      (∑' n : ℕ, jBaseWeight n / (n : ℝ) * Real.log n) := by
  have h := (TrivSqZeroExt.continuous_snd.tendsto (∑' n : ℕ, jBaseJet n)).comp
    jBaseJet_eulerProduct
  change Tendsto (fun s : Finset Nat.Primes =>
    (∏ p ∈ s, oneJet (-Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1)))).snd)
    atTop (𝓝 ((∑' n : ℕ, jBaseJet n).snd)) at h
  simp_rw [prod_one_jet] at h
  change Tendsto (fun s : Finset Nat.Primes =>
    ∑ p ∈ s, -Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1))) atTop
      (𝓝 (∑' n : ℕ, jBaseWeight n / (n : ℝ) * Real.log n))
  simpa only [oneJet, TrivSqZeroExt.snd_mk, jBaseJet_tsum_snd] using h

/-- The remaining universal base constant is the manuscript's prime-log sum. -/
theorem prime_log_hasSum_jConstant_one :
    HasSum (fun p : Nat.Primes => Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1))) (jConstant 1) := by
  have h := prime_log_hasSum_neg_moment.neg
  rw [← jConstant_one_eq_log_moment] at h
  simpa only [neg_div, neg_neg] using h

theorem jConstant_one_eq_prime_log_sum :
    jConstant 1 = ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1)) :=
  prime_log_hasSum_jConstant_one.tsum_eq.symm

end BrunTitchmarsh
