import Goldbach.RankinPrimeTable

/-! The corner loop filters a finite certified table by a signed, rounded
cutoff. Values beyond 20,000 saturate at the original strict table boundary. -/
open scoped BigOperators
namespace Goldbach
namespace PrimeTable

def cornerPrimes (n : ℤ) : List ℕ := sourcePrimes.filter (fun p => decide ((p : ℤ) < n))

theorem mem_cornerPrimes {p : ℕ} {n : ℤ} :
    p ∈ cornerPrimes n ↔ p < 20000 ∧ 5 ≤ p ∧ p.Prime ∧ (p : ℤ) < n := by
  simp only [cornerPrimes,List.mem_filter,mem_sourcePrimes,decide_eq_true_eq]
  tauto

theorem cornerPrimes_nodup (n : ℤ) : (cornerPrimes n).Nodup :=
  sourcePrimes_nodup.filter _

theorem cornerPrimes_toFinset (n : ℤ) :
    (cornerPrimes n).toFinset = RankinSeries.Cutoff.primes (min n.toNat 20000) := by
  ext p
  simp only [List.mem_toFinset,mem_cornerPrimes,RankinSeries.Cutoff.primes,
    ArithmeticSupports.mem_roughPrimes,lt_min_iff]
  constructor
  · rintro ⟨hp,h5,hprime,hpn⟩
    exact ⟨⟨by omega,hp⟩,h5,hprime⟩
  · rintro ⟨⟨hpn,hp⟩,h5,hprime⟩
    exact ⟨hp,h5,hprime,by omega⟩

theorem sum_cornerPrimes {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℤ) :
    ((cornerPrimes n).map f).sum = ∑ p ∈ RankinSeries.Cutoff.primes (min n.toNat 20000), f p :=
  (List.sum_toFinset f (cornerPrimes_nodup n)).symm.trans
    (congrArg (fun P : Finset ℕ => P.sum f) (cornerPrimes_toFinset n))

theorem cornerPrimes_saturated {n : ℤ} (hn : 20000 ≤ n) : cornerPrimes n = sourcePrimes := by
  apply List.filter_eq_self.mpr
  intro p hp
  have h := (mem_sourcePrimes.mp hp).1
  simp only [decide_eq_true_eq]
  omega

theorem subset_cornerPrimes {P : Finset ℕ} {q : ℝ} {n : ℤ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hPq : ∀ p ∈ P, (p : ℝ) < q) (hq20 : q ≤ 20000) (hqn : q ≤ (n : ℝ)) :
    P ⊆ (cornerPrimes n).toFinset := by
  intro p hp
  apply List.mem_toFinset.mpr
  apply mem_cornerPrimes.mpr
  have hp20 : (p : ℝ) < 20000 := (hPq p hp).trans_le hq20
  have hpn : (p : ℝ) < n := (hPq p hp).trans_le hqn
  exact ⟨by exact_mod_cast hp20,h5 p hp,hprime p hp,by exact_mod_cast hpn⟩

end PrimeTable
end Goldbach
