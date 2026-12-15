import LinnikQuadraticApDag.Specs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Range

namespace LinnikQuadraticApDag.WheelModuli16To30Witness

private theorem table :
    ∀ q ∈ ({16, 24, 30} : Finset ℕ), ∀ r ∈ Finset.range q, Nat.gcd r q = 1 →
      ∃ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 73} : Finset ℕ), Nat.Prime p ∧ p % q = r ∧ p ≤ 2 * q ^ 2 := by
  decide

theorem wheel_moduli_16_24_30_linnik_ok : Specs.WheelModuli16To30WitnessSpec := by
  intro q r hq _ hr hg
  have hmem : q ∈ ({16, 24, 30} : Finset ℕ) := by simpa using hq
  obtain ⟨p, _, hp, hmod, hbound⟩ := table q hmem r (Finset.mem_range.mpr hr) hg
  exact ⟨p, hp, hmod.trans (Nat.mod_eq_of_lt hr).symm, by exact_mod_cast hbound⟩

end LinnikQuadraticApDag.WheelModuli16To30Witness
