import EuclidMullinDag.Specs

open scoped Classical

namespace EuclidMullinDag.EuclidMullinAlwaysPrimeAndInjectiveWitness

open EuclidMullinDag.Specs

private theorem productAtLeastTwo (n : ℕ) : 2 ≤ euclidMullinProd n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [euclidMullinProd]
    have hpos := Nat.minFac_pos (1 + euclidMullinProd n)
    exact ih.trans (Nat.le_mul_of_pos_right _ hpos)

private theorem euclidPrime (n : ℕ) : Nat.Prime (euclidMullin n) := by
  cases n with
  | zero => exact Nat.prime_two
  | succ n =>
    have hprod := productAtLeastTwo n
    exact Nat.minFac_prime (by omega)

private theorem termDividesProduct (i n : ℕ) (hin : i ≤ n) :
    euclidMullin i ∣ euclidMullinProd n := by
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact dvd_refl 2
  | succ n ih =>
    rw [euclidMullinProd]
    by_cases h : i ≤ n
    · exact dvd_mul_of_dvd_left (ih h) _
    · have hi : i = n + 1 := by omega
      subst i
      exact dvd_mul_left _ _
theorem euclid_mullin_prime_inj_ok : EuclidMullinDag.Specs.EuclidMullinAlwaysPrimeAndInjectiveWitnessSpec := by
  refine ⟨euclidPrime, ?_⟩
  intro i j hij
  cases j with
  | zero => omega
  | succ j =>
    intro he
    have hd : euclidMullin (j + 1) ∣ euclidMullinProd j := he ▸ termDividesProduct i j (by omega)
    have hnext : euclidMullin (j + 1) ∣ 1 + euclidMullinProd j := Nat.minFac_dvd _
    have hOne : euclidMullin (j + 1) ∣ 1 := (Nat.dvd_add_iff_left hd).2 hnext
    exact (euclidPrime (j + 1)).ne_one (Nat.dvd_one.mp hOne)

end EuclidMullinDag.EuclidMullinAlwaysPrimeAndInjectiveWitness
