import Erdos688CoveringDag.Specs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped Classical

namespace Erdos688CoveringDag.UnionBoundCoveringDensityObstructionWitness

open Erdos688CoveringDag.Specs

theorem union_bound_erdos688_ok : Erdos688CoveringDag.Specs.UnionBoundCoveringDensityObstructionWitnessSpec := by
  intro n P a _ _ hcover
  classical
  let S (p : ℕ) := (Finset.Icc 1 n).filter (fun m => m % p = a p % p)
  have hsub : Finset.Icc 1 n ⊆ P.biUnion S := by
    intro m hm
    obtain ⟨p, hp, hm'⟩ := hcover m hm
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hm, hm'⟩⟩
  have hcard (p : ℕ) : (S p).card ≤ n / p + 1 := by
    let f (m : ℕ) := m / p
    have hi : Set.InjOn f (S p : Set ℕ) := by
      intro x hx y hy hxy
      have hm := ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm
      calc
        x = x % p + p * (x / p) := (Nat.mod_add_div x p).symm
        _ = y % p + p * (y / p) := by rw [hm]; exact congrArg (fun q => y % p + p * q) hxy
        _ = y := Nat.mod_add_div y p
    have hf : (S p).image f ⊆ Finset.Iic (n / p) := by
      intro u hu
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_Iic.mpr (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2)
    simpa only [Finset.card_image_of_injOn hi, Nat.card_Iic] using Finset.card_le_card hf
  calc
    n = (Finset.Icc 1 n).card := by simp
    _ ≤ (P.biUnion S).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, (S p).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ P, (n / p + 1) := Finset.sum_le_sum fun p _ => hcard p

end Erdos688CoveringDag.UnionBoundCoveringDensityObstructionWitness
