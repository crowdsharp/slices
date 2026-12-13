import KurepaLeftFactorialDag.Specs
import Mathlib.Algebra.Ring.Divisibility.Basic

open scoped Classical

namespace KurepaLeftFactorialDag.TailFactorialModPrimeAdapter


theorem tail_factorial_mod_prime_ok : KurepaLeftFactorialDag.Specs.TailFactorialModPrimeAdapterSpec := by
  intro p n hp hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : Specs.leftFact (p + (j + 1)) =
        Specs.leftFact (p + j) + Nat.factorial (p + j) := by
      unfold Specs.leftFact
      rw [← Nat.add_assoc, Finset.sum_range_succ]
    have hd : p ∣ Nat.factorial (p + j) := Nat.dvd_factorial (by omega) (by omega)
    rw [hstep, ← Nat.dvd_add_iff_left hd]
    exact ih (by omega)

end KurepaLeftFactorialDag.TailFactorialModPrimeAdapter
