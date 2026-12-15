import ErdosTernary2nDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace ErdosTernary2nDag.Mod18FourteenOfEighteenEliminator

private theorem bottom_digits (a k : ℕ) (hk : k ≤ 2) :
    (a / 3^k) % 3 = ((a % 27) / 3^k) % 3 := by
  interval_cases k <;> norm_num <;> omega

private theorem small_residue_digit (r : ℕ) (hlt : r < 18)
    (hr : r ∉ ({0, 2, 6, 8} : Finset ℕ)) :
    ∃ k : ℕ, k ≤ 2 ∧ ((2^r % 27) / 3^k) % 3 = 2 := by
  interval_cases r
  · simp at hr
  · exact ⟨0, by decide, by decide⟩
  · simp at hr
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · simp at hr
  · exact ⟨0, by decide, by decide⟩
  · simp at hr
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

theorem mod18_ternary_2n_ok : ErdosTernary2nDag.Specs.Mod18FourteenOfEighteenEliminatorSpec := by
  intro n hn
  have hrest : (2^18)^(n/18) % 27 = 1 := by
    rw [Nat.pow_mod]
    change 1^(n/18) % 27 = 1
    simp
  have hpow : 2^n % 27 = 2^(n%18) % 27 := by
    calc
      2^n % 27 = ((2^18)^(n/18) * 2^(n%18)) % 27 := by
        have he : 18 * (n/18) + n%18 = n := by omega
        rw [← pow_mul, ← pow_add, he]
      _ = _ := by rw [Nat.mul_mod, hrest, one_mul, Nat.mod_mod]
  obtain ⟨k, hk, he⟩ := small_residue_digit (n % 18) (Nat.mod_lt _ (by decide)) hn
  exact ⟨k, by rw [bottom_digits _ _ hk, hpow]; exact he⟩

end ErdosTernary2nDag.Mod18FourteenOfEighteenEliminator
