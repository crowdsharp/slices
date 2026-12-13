import SierpinskiRieselDag.Specs
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Range

namespace SierpinskiRieselDag.Selfridge78557CoveringWitness

private def coveringSet : Finset ℕ := {3, 5, 7, 13, 19, 37, 73}

private theorem residueCover :
    ∀ r ∈ Finset.range 36, ∃ p ∈ coveringSet,
      p ∣ (78557 * 2 ^ r + 1) ∧ 2 ^ 36 ≡ 1 [MOD p] := by
  decide

theorem selfridge_78557_covering_ok :
    Specs.Selfridge78557CoveringWitnessSpec := by
  have cover : ∀ n : ℕ, ∃ p ∈ coveringSet, p ∣ (78557 * 2 ^ n + 1) := by
    intro n
    let r := n % 36
    obtain ⟨p, hp, hd, hperiod⟩ := residueCover r
      (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have hpow : 2 ^ n ≡ 2 ^ r [MOD p] := calc
      2 ^ n = (2 ^ 36) ^ (n / 36) * 2 ^ r := by
        rw [← pow_mul, ← pow_add]
        exact congrArg (2 ^ ·) (Nat.div_add_mod n 36).symm
      _ ≡ 1 ^ (n / 36) * 2 ^ r [MOD p] := (hperiod.pow _).mul (Nat.ModEq.refl _)
      _ = 2 ^ r := by simp
    exact ⟨p, hp, Nat.modEq_zero_iff_dvd.mp
      (((hpow.mul_left 78557).add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr hd))⟩
  refine ⟨fun n _ => cover n, ?_⟩
  intro n _ hprime
  obtain ⟨p, hp, hd⟩ := cover n
  have hpBounds : ∀ p ∈ coveringSet, 1 < p ∧ p ≤ 73 := by decide
  obtain ⟨hp1, hp2⟩ := hpBounds p hp
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  rcases (Nat.dvd_prime hprime).mp hd with he | he <;> omega

end SierpinskiRieselDag.Selfridge78557CoveringWitness
