import ErdosMoserDag.Specs
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace ErdosMoserDag.ExponentBelowBaseGrowthAdapter


private lemma first_two_binomial_terms (j n : ℕ) :
    j ^ (n + 1) + (n + 1) * j ^ n ≤ (j + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      j ^ (n+1+1) + (n+1+1) * j ^ (n+1) =
          (j ^ (n+1) + (n+1) * j ^ n) * j + j ^ (n+1) := by
            simp only [pow_succ]
            ring
      _ ≤ (j+1) ^ (n+1) * j + (j+1) ^ (n+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right j ih)
          (Nat.pow_le_pow_left (Nat.le_succ j) _)
      _ = (j+1) ^ (n+1+1) := by rw [pow_succ (j+1) (n+1), Nat.mul_succ ((j+1) ^ (n+1)) j]

private lemma adjacent_powers_double (j k : ℕ) (hjk : j ≤ k) (hk : 1 ≤ k) :
    2 * j ^ k ≤ (j+1) ^ k := by
  cases k with
  | zero => omega
  | succ n =>
    calc
      2 * j ^ (n+1) = j ^ (n+1) + j * j ^ n := by rw [two_mul, pow_succ j n]; ring
      _ ≤ j ^ (n+1) + (n+1) * j ^ n :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hjk) _
      _ ≤ (j+1) ^ (n+1) := first_two_binomial_terms _ _

theorem exponent_below_base_ok : ErdosMoserDag.Specs.ExponentBelowBaseGrowthAdapterSpec := by

  intro m k hm hk h
  by_contra! hkm
  let S (a : ℕ) := ∑ j ∈ Finset.Icc 1 a, j ^ k
  have hs (a : ℕ) : S (a+1) = S a + (a+1) ^ k := by
    have hi : Finset.Icc 1 (a+1) = insert (a+1) (Finset.Icc 1 a) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    unfold S
    rw [hi, Finset.sum_insert (by simp)]
    exact Nat.add_comm _ _
  have hsum : ∀ a < m, S a < (a+1) ^ k := by
    intro a
    induction a with
    | zero => simp [S]
    | succ a ih =>
      intro ha
      have hi := ih (by omega)
      calc
        S (a+1) = S a + (a+1) ^ k := hs a
        _ < 2 * (a+1) ^ k := by omega
        _ ≤ (a+1+1) ^ k := adjacent_powers_double (a+1) k (by omega) (by omega)
  have hlt := hsum (m-1) (by omega)
  have he : m - 1 + 1 = m := by omega
  rw [he] at hlt
  exact hlt.ne h


end ErdosMoserDag.ExponentBelowBaseGrowthAdapter
