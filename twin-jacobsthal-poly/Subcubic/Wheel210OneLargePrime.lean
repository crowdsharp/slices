import Subcubic.Wheel210LargePrime

/-! The exact one-large-prime subtraction identity. Both prime endpoints
z <= q <= W are included; the small-prime product uses p < z. -/
namespace Subcubic.Wheel210
open scoped BigOperators
open Oppermann

noncomputable def excludedRadicals (W z : ℝ) : Finset ℕ :=
  (radicals W).filter (fun d => ¬ d ∣ sieveProduct z)

theorem mem_excludedRadicals {W z : ℝ} {d : ℕ} :
    d ∈ excludedRadicals W z ↔ d ∈ radicals W ∧ ¬ d ∣ sieveProduct z :=
  Finset.mem_filter

theorem large_prime_cofactor_properties {W z : ℝ}
    (hW : 0 ≤ W) (hz : 7 < z) (hWz : W < z^2) {q r : ℕ}
    (hq : q ∈ largePrimes W z) (hr : r ∈ radicals (W/(q : ℝ))) :
    q*r ∈ excludedRadicals W z ∧ (r : ℝ) < z ∧
      r ∣ sieveProduct z ∧ q.Coprime r := by
  obtain ⟨hqp, hqz, _⟩ := (mem_largePrimes hW).mp hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hdivW : 0 ≤ W/(q : ℝ) := div_nonneg hW hqR.le
  obtain ⟨hr0, hrW, hrs, _⟩ := (mem_radicals hdivW).mp hr
  have hqr : (q : ℝ)*(r : ℝ) ≤ W := by
    have h := (le_div_iff₀ hqR).mp hrW
    nlinarith only [h]
  have hrz := cofactor_lt_cutoff (by linarith : 0 ≤ z) hWz hqz hqr
  have hrq : r < q := by exact_mod_cast hrz.trans_le hqz
  have hcop := prime_coprime_of_cofactor_lt hqp hr0 hrq
  have hq7 : 7 < q := by exact_mod_cast hz.trans_le hqz
  have hqc := prime_coprime_210_of_seven_lt hqp hq7
  have hmem := (radicals_mul_iff hW hqp.pos hqp.squarefree hqc).mpr ⟨hr, hcop⟩
  refine ⟨mem_excludedRadicals.mpr ⟨hmem, ?_⟩, hrz, ?_, hcop⟩
  · intro hdvd
    exact (hqp.coprime_iff_not_dvd.mp (prime_coprime_sieveProduct hqp hqz))
      ((dvd_mul_right q r).trans hdvd)
  · apply (squarefree_dvd_sieveProduct_iff hrs z).mpr
    intro p hp hpr
    have hprR : (p : ℝ) ≤ r := by exact_mod_cast Nat.le_of_dvd hr0 hpr
    exact hprR.trans_lt hrz

theorem excludedRadicals_factorization {W z : ℝ}
    (hW : 0 ≤ W) (hz : 7 < z) {d : ℕ} (hd : d ∈ excludedRadicals W z) :
    ∃ q ∈ largePrimes W z, ∃ r ∈ radicals (W/(q : ℝ)), q*r = d := by
  obtain ⟨hdr, hdnot⟩ := mem_excludedRadicals.mp hd
  obtain ⟨hd0, hdW, hds, _⟩ := (mem_radicals hW).mp hdr
  obtain ⟨q, hqp, hqd, hqz⟩ := exists_large_prime_of_not_dvd hds hdnot
  have hqW : (q : ℝ) ≤ W :=
    (by exact_mod_cast Nat.le_of_dvd hd0 hqd : (q : ℝ) ≤ d).trans hdW
  have hq7 : 7 < q := by exact_mod_cast hz.trans_le hqz
  have hqc := prime_coprime_210_of_seven_lt hqp hq7
  have he : q*(d/q) = d := Nat.mul_div_cancel' hqd
  refine ⟨q, (mem_largePrimes hW).mpr ⟨hqp, hqz, hqW⟩, d/q, ?_, he⟩
  exact ((radicals_mul_iff hW hqp.pos hqp.squarefree hqc).mp (he.symm ▸ hdr)).1

theorem large_prime_factorization_injective {W z : ℝ}
    (hW : 0 ≤ W) (hz : 7 < z) (hWz : W < z^2)
    {q r q' r' : ℕ} (hq : q ∈ largePrimes W z) (hr : r ∈ radicals (W/(q : ℝ)))
    (hq' : q' ∈ largePrimes W z) (hr' : r' ∈ radicals (W/(q' : ℝ)))
    (he : q*r = q'*r') : q = q' ∧ r = r' := by
  have hprod := (large_prime_cofactor_properties hW hz hWz hq hr).1
  have hrad := (mem_excludedRadicals.mp hprod).1
  obtain ⟨hd0, hdW, _, _⟩ := (mem_radicals hW).mp hrad
  obtain ⟨hqp, hqz, _⟩ := (mem_largePrimes hW).mp hq
  obtain ⟨hq'p, hq'z, _⟩ := (mem_largePrimes hW).mp hq'
  have hq'd : q' ∣ q*r := he.symm ▸ dvd_mul_right q' r'
  have hqq := large_prime_unique (by linarith : 0 ≤ z) hWz hd0 hdW
    hqp hq'p hqz hq'z (dvd_mul_right q r) hq'd
  subst q'
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hqp.pos he⟩

theorem excludedRadicals_sum_factorization {W z : ℝ}
    (hW : 0 ≤ W) (hz : 7 < z) (hWz : W < z^2) (f : ℕ → ℝ) :
    (∑ d ∈ excludedRadicals W z, f d) =
      ∑ q ∈ largePrimes W z, ∑ r ∈ radicals (W/(q : ℝ)), f (q*r) := by
  classical
  rw [← Finset.sum_sigma (largePrimes W z) (fun q => radicals (W/(q : ℝ)))
    (fun a => f (a.1*a.2))]
  symm
  apply Finset.sum_bij (fun a _ => a.1*a.2)
  · intro a ha
    obtain ⟨hq, hr⟩ := Finset.mem_sigma.mp ha
    exact (large_prime_cofactor_properties hW hz hWz hq hr).1
  · rintro ⟨q,r⟩ ha ⟨q',r'⟩ hb he
    obtain ⟨hq, hr⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hq', hr'⟩ := Finset.mem_sigma.mp hb
    obtain ⟨hqq, hrr⟩ := large_prime_factorization_injective hW hz hWz hq hr hq' hr' he
    dsimp only at hqq hrr
    subst q'
    subst r'
    rfl
  · intro d hd
    obtain ⟨q, hq, r, hr, he⟩ := excludedRadicals_factorization hW hz hd
    exact ⟨⟨q,r⟩, Finset.mem_sigma.mpr ⟨hq,hr⟩, he⟩
  · intro a ha
    rfl

theorem excludedRadicals_totient_sum {W z : ℝ}
    (hW : 0 ≤ W) (hz : 7 < z) (hWz : W < z^2) :
    (∑ d ∈ excludedRadicals W z, (d.totient : ℝ)⁻¹) =
      ∑ q ∈ largePrimes W z, ((q : ℝ)-1)⁻¹ * fullSelbergDenominator (W/(q : ℝ)) := by
  rw [excludedRadicals_sum_factorization hW hz hWz]
  apply Finset.sum_congr rfl
  intro q hq
  rw [fullSelbergDenominator, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hc := (large_prime_cofactor_properties hW hz hWz hq hr).2.2.2
  have hp := ((mem_largePrimes hW).mp hq).1
  rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.cast_mul,
    Nat.cast_sub hp.one_lt.le, Nat.cast_one, mul_inv]

theorem selbergDenominator_add_excluded (W z : ℝ) :
    selbergDenominator W z + (∑ d ∈ excludedRadicals W z, (d.totient : ℝ)⁻¹) =
      fullSelbergDenominator W := by
  classical
  exact Finset.sum_filter_add_sum_filter_not (radicals W)
    (fun d => d ∣ sieveProduct z) (fun d => (d.totient : ℝ)⁻¹)

/-- Exact manuscript denominator formula with closed large-prime endpoints. -/
theorem selbergDenominator_one_large_prime {W z : ℝ}
    (hW : 0 ≤ W) (hz : 7 < z) (hWz : W < z^2) :
    selbergDenominator W z = fullSelbergDenominator W -
      ∑ q ∈ largePrimes W z, ((q : ℝ)-1)⁻¹ * fullSelbergDenominator (W/(q : ℝ)) := by
  have h := selbergDenominator_add_excluded W z
  rw [excludedRadicals_totient_sum hW hz hWz] at h
  linarith only [h]

end Subcubic.Wheel210
