import FactorialPrimesDag.Specs

open scoped Classical

namespace FactorialPrimesDag.FactorialOffsetNoPrimeFactorUpToNWitness


theorem fact_offset_coprime_le_n_ok : FactorialPrimesDag.Specs.FactorialOffsetNoPrimeFactorUpToNWitnessSpec := by
  intro n p _ hp hpn
  have hfac : p ∣ n.factorial := Nat.dvd_factorial hp.pos hpn
  have hone : ¬ p ∣ 1 := by simp [hp.ne_one]
  refine ⟨fun hadd => hone ((Nat.dvd_add_iff_right hfac).2 hadd), ?_⟩
  intro hsub
  have hsum : p ∣ n.factorial - 1 + 1 := by
    rw [Nat.sub_add_cancel (Nat.factorial_pos n)]
    exact hfac
  exact hone ((Nat.dvd_add_iff_right hsub).2 hsum)

end FactorialPrimesDag.FactorialOffsetNoPrimeFactorUpToNWitness
