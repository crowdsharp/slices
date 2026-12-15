import LiouvilleDivisorDag.Specs
import Mathlib.Tactic.Ring
namespace LiouvilleDivisorDag.NicomachusCubesWitness
open LiouvilleDivisorDag.Specs
theorem nicomachus_cubes_ok : NicomachusCubesWitnessSpec := by
  have hsum (m : ℕ) : 2 * (∑ k ∈ Finset.range m, (k + 1)) = m * (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      ring
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    let S := ∑ k ∈ Finset.range m, (k + 1)
    calc
      S ^ 2 + (m + 1) ^ 3 = S ^ 2 + (m + 1) * (2 * S + (m + 1)) := by
        rw [show 2 * S = m * (m + 1) from hsum m]
        ring
      _ = (S + (m + 1)) ^ 2 := by ring
#print axioms nicomachus_cubes_ok
end LiouvilleDivisorDag.NicomachusCubesWitness
