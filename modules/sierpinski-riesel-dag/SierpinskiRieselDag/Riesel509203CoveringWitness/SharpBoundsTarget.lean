import SierpinskiRieselDag.Specs
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Range

namespace SierpinskiRieselDag.Riesel509203CoveringWitness

private def coveringSet : Finset ℕ := {3, 5, 7, 13, 17, 241}

private theorem residueCover :
    ∀ r ∈ Finset.range 24, ∃ p ∈ coveringSet,
      p ∣ (509203 * 2 ^ r - 1) ∧ 2 ^ 24 ≡ 1 [MOD p] := by
  decide

theorem riesel_509203_covering_ok :
    Specs.Riesel509203CoveringWitnessSpec := by
  have cover : ∀ n : ℕ, ∃ p ∈ coveringSet, p ∣ (509203 * 2 ^ n - 1) := by
    intro n
    let r := n % 24
    obtain ⟨p, hp, hd, hperiod⟩ := residueCover r
      (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have hpow : 2 ^ n ≡ 2 ^ r [MOD p] := calc
      2 ^ n = (2 ^ 24) ^ (n / 24) * 2 ^ r := by
        rw [← pow_mul, ← pow_add]
        exact congrArg (2 ^ ·) (Nat.div_add_mod n 24).symm
      _ ≡ 1 ^ (n / 24) * 2 ^ r [MOD p] := (hperiod.pow _).mul (Nat.ModEq.refl _)
      _ = 2 ^ r := by simp
    have hr : 1 ≡ 509203 * 2 ^ r [MOD p] := (Nat.modEq_iff_dvd' (by
      have hpow : 0 < 2 ^ r := Nat.pow_pos (by decide)
      omega)).mpr hd
    have hn : 1 ≡ 509203 * 2 ^ n [MOD p] := hr.trans (hpow.mul_left 509203).symm
    exact ⟨p, hp, (Nat.modEq_iff_dvd' (by
      have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
      omega)).mp hn⟩
  refine ⟨fun n _ => cover n, ?_⟩
  intro n _ hprime
  obtain ⟨p, hp, hd⟩ := cover n
  have hpBounds : ∀ p ∈ coveringSet, 1 < p ∧ p ≤ 241 := by decide
  obtain ⟨hp1, hp2⟩ := hpBounds p hp
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
  rcases (Nat.dvd_prime hprime).mp hd with he | he <;> omega

end SierpinskiRieselDag.Riesel509203CoveringWitness
