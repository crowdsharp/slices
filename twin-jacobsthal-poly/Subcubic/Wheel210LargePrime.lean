import Subcubic.Wheel210SelbergSupport
import Subcubic.SelbergCofactorFormula

/-! Exact prime-factor separation below the square of the sieve cutoff. -/
namespace Subcubic.Wheel210
open scoped BigOperators
open Oppermann

theorem squarefree_dvd_sieveProduct_iff {d : ℕ} (hd : Squarefree d) (z : ℝ) :
    d ∣ sieveProduct z ↔ ∀ q : ℕ, q.Prime → q ∣ d → (q : ℝ) < z := by
  constructor
  · intro h q hq hqd
    have hqp := hqd.trans h
    obtain ⟨p, hp, hdiv⟩ := (hq.prime.dvd_finset_prod_iff _).mp hqp
    have hpp := (mem_primeWindow.mp hp).1
    have he := (Nat.dvd_prime hpp).mp hdiv
    rcases he with he | he
    · exact (hq.ne_one he).elim
    · subst p
      exact (mem_primeWindow.mp hp).2.2
  · intro h
    rw [← Nat.prod_primeFactors_of_squarefree hd]
    apply Finset.prod_dvd_prod_of_subset
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    exact mem_primeWindow.mpr ⟨hp, Nat.cast_nonneg q,
      h q hp (Nat.dvd_of_mem_primeFactors hq)⟩

theorem exists_large_prime_of_not_dvd {d : ℕ} (hd : Squarefree d) {z : ℝ}
    (hnot : ¬ d ∣ sieveProduct z) :
    ∃ q : ℕ, q.Prime ∧ q ∣ d ∧ z ≤ (q : ℝ) := by
  classical
  by_contra h
  apply hnot
  apply (squarefree_dvd_sieveProduct_iff hd z).mpr
  intro q hq hqd
  by_contra hqz
  exact h ⟨q, hq, hqd, le_of_not_gt hqz⟩

theorem large_prime_unique {W z : ℝ} (hz : 0 ≤ z) (hWz : W < z^2)
    {d p q : ℕ} (hd0 : 0 < d) (hdW : (d : ℝ) ≤ W)
    (hp : p.Prime) (hq : q.Prime) (hpz : z ≤ (p : ℝ)) (hqz : z ≤ (q : ℝ))
    (hpd : p ∣ d) (hqd : q ∣ d) : p = q := by
  by_contra hpq
  have hc := (Nat.coprime_primes hp hq).mpr hpq
  have hmul := hc.mul_dvd_of_dvd_of_dvd hpd hqd
  have hn := Nat.le_of_dvd hd0 hmul
  have hr : (p : ℝ)*(q : ℝ) ≤ d := by exact_mod_cast hn
  have hzz := mul_le_mul hpz hqz hz (hz.trans hpz)
  nlinarith only [hzz, hr, hdW, hWz]

theorem cofactor_lt_cutoff {W z : ℝ} (hz : 0 ≤ z) (hWz : W < z^2)
    {q r : ℕ} (hqz : z ≤ (q : ℝ)) (hqr : (q : ℝ)*(r : ℝ) ≤ W) :
    (r : ℝ) < z := by
  by_contra hr
  have hzz := mul_le_mul hqz (le_of_not_gt hr) hz (hz.trans hqz)
  nlinarith only [hzz, hqr, hWz]

theorem prime_coprime_of_cofactor_lt {q r : ℕ} (hq : q.Prime) (hr : 0 < r)
    (hlt : r < q) : q.Coprime r := by
  apply hq.coprime_iff_not_dvd.mpr
  intro hdiv
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hr hdiv)

theorem prime_coprime_210_of_seven_lt {q : ℕ} (hq : q.Prime) (h7 : 7 < q) :
    q.Coprime 210 := by
  have h2 : q.Coprime 2 := (Nat.coprime_primes hq (by decide)).mpr (by omega)
  have h3 : q.Coprime 3 := (Nat.coprime_primes hq (by decide)).mpr (by omega)
  have h5 : q.Coprime 5 := (Nat.coprime_primes hq (by decide)).mpr (by omega)
  have h7' : q.Coprime 7 := (Nat.coprime_primes hq (by decide)).mpr (by omega)
  simpa using (h2.mul_right h3).mul_right (h5.mul_right h7')

theorem radicals_mul_iff {W : ℝ} (hW : 0 ≤ W) {q r : ℕ}
    (hq0 : 0 < q) (hqs : Squarefree q) (hqc : q.Coprime 210) :
    q*r ∈ radicals W ↔ r ∈ radicals (W/(q : ℝ)) ∧ q.Coprime r := by
  have hqo : Odd q := (hqc.of_dvd_right (by norm_num : 2 ∣ 210)).odd_of_right
  simp only [radicals, Finset.mem_filter, oddRadicals_mul_iff hW hq0 hqo hqs,
    Nat.coprime_mul_iff_left]
  tauto

noncomputable def largePrimes (W z : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊W⌋₊).filter (fun q => q.Prime ∧ z ≤ (q : ℝ))

theorem mem_largePrimes {W z : ℝ} (hW : 0 ≤ W) {q : ℕ} :
    q ∈ largePrimes W z ↔ q.Prime ∧ z ≤ (q : ℝ) ∧ (q : ℝ) ≤ W := by
  simp only [largePrimes, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hqW⟩, hp, hz⟩
    exact ⟨hp, hz, (Nat.le_floor_iff hW).mp hqW⟩
  · rintro ⟨hp, hz, hqW⟩
    exact ⟨⟨hp.one_lt.le, (Nat.le_floor_iff hW).mpr hqW⟩, hp, hz⟩

theorem radicals_dvd_sieveProduct_of_lt {W z : ℝ} (hW : 0 ≤ W) (hWz : W < z)
    {d : ℕ} (hd : d ∈ radicals W) : d ∣ sieveProduct z := by
  obtain ⟨hd0, hdW, hds, _⟩ := (mem_radicals hW).mp hd
  apply (squarefree_dvd_sieveProduct_iff hds z).mpr
  intro q hq hqd
  have hqdR : (q : ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd hd0 hqd
  exact (hqdR.trans hdW).trans_lt hWz

theorem conditionedRadicals_eq_of_lt {W z : ℝ} (hW : 0 ≤ W) (hWz : W < z) :
    conditionedRadicals W z = radicals W := by
  apply Finset.filter_true_of_mem
  exact fun _ hd => radicals_dvd_sieveProduct_of_lt hW hWz hd

theorem selbergDenominator_eq_full_of_lt {W z : ℝ} (hW : 0 ≤ W) (hWz : W < z) :
    selbergDenominator W z = fullSelbergDenominator W := by
  rw [selbergDenominator, conditionedRadicals_eq_of_lt hW hWz]
  rfl

end Subcubic.Wheel210
