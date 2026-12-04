import Pass80Small

namespace TwinBrunSieve.Certificate80
theorem primeCheck_sound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  unfold primeCheck at h
  split at h
  · rename_i hb
    exact (small_class (by omega : p<550)).1.mp h
  · rename_i hbig
    obtain ⟨hcap,hcop⟩ := of_decide_eq_true h
    by_contra hn
    let d := p.minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0<p) hn
    have hb : d<550 := by
      by_contra hh
      have hh' := Nat.mul_self_le_mul_self (show 550≤d by omega)
      dsimp [d] at hh'
      rw [pow_two] at hs
      omega
    have hdiv : d ∣ p.gcd smallProduct := Nat.dvd_gcd (Nat.minFac_dvd p) (smallProd_eq ▸ List.dvd_prod ((small_class hb).2.mp hd))
    rw [show p.gcd smallProduct=1 from hcop] at hdiv
    exact hd.ne_one (Nat.eq_one_of_dvd_one hdiv)

private theorem prime_not_dvd_product {p : ℕ} (hp : p.Prime) (ps : List ℕ)
    (h : ∀ d∈ps, 0<d ∧ d<p) : ¬ p ∣ ps.prod := by
  induction ps with
  | nil => simpa using hp.ne_one
  | cons d rest ih =>
    rw [List.prod_cons,hp.dvd_mul,not_or]
    exact ⟨fun hd => (not_le.mpr (h d (by simp)).2) (Nat.le_of_dvd (h d (by simp)).1 hd),
      ih (fun n hn => h n (List.mem_cons_of_mem _ hn))⟩

theorem primeCheck_iff {p : ℕ} (hb : p≤300002) : primeCheck p = true ↔ p.Prime := by
  refine ⟨primeCheck_sound,fun hp => ?_⟩
  by_cases h : p≤549
  · simpa [primeCheck,h] using (small_class (p:=p) (by omega)).1.mpr hp
  · have hu : p≤300000 := by
      by_contra hgt
      rcases (show p=300001 ∨ p=300002 by omega) with rfl|rfl
      · exact (by norm_num : ¬ Nat.Prime 300001) hp
      · exact (by norm_num : ¬ Nat.Prime 300002) hp
    have hn : ¬p∣smallPrimes.prod := prime_not_dvd_product hp _ (fun d hd =>
      ⟨(divisor_limits hd).1, lt_of_le_of_lt (divisor_limits hd).2 (by omega)⟩)
    rw [smallProd_eq] at hn
    rw [primeCheck,if_neg h,decide_eq_true_eq]
    exact ⟨hu,hp.coprime_iff_not_dvd.mpr hn⟩

end TwinBrunSieve.Certificate80
