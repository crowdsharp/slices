import OddWeirdNumbersDag.Specs

open scoped Classical

namespace OddWeirdNumbersDag.PrimePowerDeficientNotWeirdEliminator

private theorem geometricLt (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    (∑ j ∈ Finset.range k, p ^ j) < p ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ]
    calc
      _ < p ^ j + p ^ j := Nat.add_lt_add_right ih _
      _ = p ^ j * 2 := (Nat.mul_two _).symm
      _ ≤ p ^ j * p := Nat.mul_le_mul_left _ hp

theorem prime_power_not_weird_ok : OddWeirdNumbersDag.Specs.PrimePowerDeficientNotWeirdEliminatorSpec := by
  intro p k hp hweird
  have hsum := hweird.1
  rw [Nat.properDivisors_prime_pow hp, Finset.sum_map] at hsum
  exact (not_lt_of_ge (geometricLt p hp.two_le k).le) hsum

end OddWeirdNumbersDag.PrimePowerDeficientNotWeirdEliminator
