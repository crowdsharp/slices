import Subcubic.Wheel210HarmonicUpper
import Subcubic.Wheel210EulerSupport

/-! The full denominator is bounded by the coprime harmonic sum times
a finite Euler product. All divisor rearrangements use the actual support. -/
namespace Subcubic.Wheel210
open scoped BigOperators

theorem squarefree_inverse_totient_product {n : ℕ} (hn : Squarefree n) :
    (n.totient : ℝ)⁻¹ = ∏ p ∈ n.primeFactors, ((p-1 : ℕ) : ℝ)⁻¹ := by
  rw [← squarefreeTotient_eq hn]
  simp only [squarefreeTotient, Nat.cast_prod, Finset.prod_inv_distrib]

theorem squarefree_inverse_totient_divisors {n : ℕ} (hn : Squarefree n) :
    (n.totient : ℝ)⁻¹ = ∑ d ∈ n.divisors, (d.totient : ℝ)⁻¹/(n : ℝ) := by
  have he : (∑ d ∈ n.divisors, (d.totient : ℝ)⁻¹) =
      (n : ℝ)/(n.totient : ℝ) := by
    calc
      _ = ∑ d ∈ n.divisors, ∏ p ∈ d.primeFactors, ((p-1 : ℕ) : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro d hd
        exact squarefree_inverse_totient_product (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = ∏ p ∈ n.primeFactors, (1+((p-1 : ℕ) : ℝ)⁻¹) := squarefree_product_divisor_sum _ hn
      _ = ∏ p ∈ n.primeFactors, (p : ℝ)/((p-1 : ℕ) : ℝ) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hpR : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
        rw [Nat.cast_sub hprime.one_le, Nat.cast_one]
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < p-1)]
      _ = _ := by
        rw [Finset.prod_div_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn,
          ← Nat.cast_prod, ← squarefreeTotient, squarefreeTotient_eq hn]
  rw [← Finset.sum_div, he]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne_zero
  rw [div_right_comm, div_self hnR, one_div]

theorem radicals_filter_dvd {W : ℝ} (hW : 0 ≤ W) {n : ℕ}
    (hn : n ∈ radicals W) : (radicals W).filter (fun d => d ∣ n) = n.divisors := by
  ext d
  have hn0 := ((mem_radicals hW).mp hn).1.ne'
  simp only [Finset.mem_filter]
  constructor
  · intro h
    exact Nat.mem_divisors.mpr ⟨h.2, hn0⟩
  · intro h
    exact ⟨radicals_divisor_closed hW hn (Nat.dvd_of_mem_divisors h), Nat.dvd_of_mem_divisors h⟩

theorem fullSelbergDenominator_divisor_rearrangement {W : ℝ} (hW : 0 ≤ W) :
    fullSelbergDenominator W = ∑ d ∈ radicals W, (d.totient : ℝ)⁻¹ *
      ∑ n ∈ (radicals W).filter (fun n => d ∣ n), (n : ℝ)⁻¹ := by
  have he : fullSelbergDenominator W =
      ∑ n ∈ radicals W, ∑ d ∈ n.divisors, (d.totient : ℝ)⁻¹/(n : ℝ) := by
    apply Finset.sum_congr rfl
    intro n hn
    exact squarefree_inverse_totient_divisors ((mem_radicals hW).mp hn).2.2.1
  rw [he]
  trans ∑ n ∈ radicals W, ∑ d ∈ (radicals W).filter (fun d => d ∣ n),
    (d.totient : ℝ)⁻¹/(n : ℝ)
  · apply Finset.sum_congr rfl
    intro n hn
    rw [radicals_filter_dvd hW hn]
  · simp only [Finset.sum_filter, Finset.mul_sum, div_eq_mul_inv, mul_ite, mul_zero]
    rw [Finset.sum_comm]

theorem radical_multiples_reciprocal_upper {W : ℝ} (hW : 0 ≤ W) {d : ℕ}
    (hd : d ∈ radicals W) :
    (∑ n ∈ (radicals W).filter (fun n => d ∣ n), (n : ℝ)⁻¹) ≤
      (d : ℝ)⁻¹ * coprimeHarmonic 210 W := by
  classical
  let S := (radicals W).filter (fun n => d ∣ n)
  have hd0 := ((mem_radicals hW).mp hd).1
  have hinj : Set.InjOn (fun n : ℕ => n/d) (↑S : Set ℕ) := by
    intro n hn m hm he
    have hn' := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    have hm' := Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
    change n/d = m/d at he
    rw [he] at hn'
    exact hn'.symm.trans hm'
  have hsub : S.image (fun n => n/d) ⊆ unitsUpTo 210 W := by
    intro r hr
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hn, hdvd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0, hnW, _, hnc⟩ := (mem_radicals hW).mp hn
    have he := Nat.mul_div_cancel' hdvd
    have hr0 : 0 < n/d := by nlinarith
    have hrn := Nat.div_le_self n d
    exact (mem_unitsUpTo hW).mpr ⟨hr0,
      (by exact_mod_cast hrn : (n/d : ℕ) ≤ (n : ℝ)).trans hnW,
      hnc.of_dvd_left (Nat.div_dvd_of_dvd hdvd)⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
  rw [Finset.sum_image hinj] at hs
  have he : (∑ n ∈ S, (n : ℝ)⁻¹) =
      (d : ℝ)⁻¹ * ∑ n ∈ S, ((n/d : ℕ) : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hmul := congrArg (fun a : ℕ => (a : ℝ)) (Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2)
    push_cast at hmul
    rw [← hmul, mul_inv]
  rw [show (∑ n ∈ (radicals W).filter (fun n => d ∣ n), (n : ℝ)⁻¹) = _ from he]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

theorem fullSelbergDenominator_le_harmonic_moment {W : ℝ} (hW : 0 ≤ W) :
    fullSelbergDenominator W ≤ coprimeHarmonic 210 W *
      ∑ d ∈ radicals W, 1/((d : ℝ)*d.totient) := by
  rw [fullSelbergDenominator_divisor_rearrangement hW, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have h := mul_le_mul_of_nonneg_left (radical_multiples_reciprocal_upper hW hd)
    (by positivity : 0 ≤ (d.totient : ℝ)⁻¹)
  convert h using 1 <;> ring

noncomputable def wheelPrimeSupport (W : ℝ) : Finset ℕ :=
  (radicals W).biUnion Nat.primeFactors

theorem wheelPrimeSupport_prime_large {W : ℝ} (hW : 0 ≤ W) {p : ℕ}
    (hp : p ∈ wheelPrimeSupport W) : p.Prime ∧ 7 < p := by
  obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hpn
  have hc := ((mem_radicals hW).mp hn).2.2.2.of_dvd_left (Nat.dvd_of_mem_primeFactors hpn)
  refine ⟨hprime, ?_⟩
  by_contra hh
  have hle : p ≤ 7 := by omega
  interval_cases p <;> norm_num at hprime hc

theorem wheel_moment_le_prime_product {W : ℝ} (hW : 0 ≤ W) :
    (∑ d ∈ radicals W, 1/((d : ℝ)*d.totient)) ≤
      ∏ p ∈ wheelPrimeSupport W, (1+wheelEulerTerm p) := by
  classical
  have hinj : Set.InjOn Nat.primeFactors (↑(radicals W) : Set ℕ) := by
    intro a ha b hb he
    rw [← Nat.prod_primeFactors_of_squarefree ((mem_radicals hW).mp ha).2.2.1,
      ← Nat.prod_primeFactors_of_squarefree ((mem_radicals hW).mp hb).2.2.1, he]
  have he : (∑ d ∈ radicals W, 1/((d : ℝ)*d.totient)) =
      ∑ t ∈ (radicals W).image Nat.primeFactors, ∏ p ∈ t, wheelEulerTerm p := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro d hd
    have hds := ((mem_radicals hW).mp hd).2.2.1
    have hp : ∀ p ∈ d.primeFactors, wheelEulerTerm p = 1/((p : ℝ)*((p-1 : ℕ) : ℝ)) := by
      intro p hpd
      have hh := wheelPrimeSupport_prime_large hW (Finset.mem_biUnion.mpr ⟨d, hd, hpd⟩)
      rw [wheelEulerTerm, if_pos hh.2, Nat.cast_sub hh.1.one_le, Nat.cast_one]
    simp_rw [Finset.prod_congr rfl hp]
    simp only [one_div]
    rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hds, ← Nat.cast_prod,
      ← squarefreeTotient, squarefreeTotient_eq hds]
  rw [he, Finset.prod_one_add]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_powerset.mpr (fun p hp => Finset.mem_biUnion.mpr ⟨d,hd,hp⟩)
  · intro t _ _
    exact Finset.prod_nonneg (fun p _ => wheelEulerTerm_nonneg p)

theorem fullSelbergDenominator_le_harmonic_product {W : ℝ} (hW : 0 ≤ W) :
    fullSelbergDenominator W ≤ coprimeHarmonic 210 W *
      ∏ p ∈ wheelPrimeSupport W, (1+wheelEulerTerm p) :=
  (fullSelbergDenominator_le_harmonic_moment hW).trans
    (mul_le_mul_of_nonneg_left (wheel_moment_le_prime_product hW) (coprimeHarmonic_nonneg 210 W))

end Subcubic.Wheel210
