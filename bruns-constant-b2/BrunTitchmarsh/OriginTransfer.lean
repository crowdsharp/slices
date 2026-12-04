import BrunTitchmarsh.RealLevelSieve
import BrunTitchmarsh.Asymptotic210Parameters
import BrunTitchmarsh.FiniteWindowAlgebra
import BrunTitchmarsh.LogSeriesBounds

/-! Move an interval starting below the sieve level to that level, at a cost
of at most the level itself. No prime-counting asymptotic is used. -/
namespace BrunTitchmarsh

theorem primeCounting_le_argument (n : ℕ) : Nat.primeCounting n ≤ n := by
  have hs : primesLE n ⊆ Finset.Icc 1 n := by
    intro p hp
    obtain ⟨hle, hprime⟩ := mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨hprime.one_le, hle⟩
  have h := Finset.card_le_card hs
  simpa [primesLE_card] using h

theorem intervalPrimeCount_le_shifted {x y W : ℝ} (hW : 0 ≤ W)
    (hx : x ≤ W) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ intervalPrimeCount W y + W := by
  have hm := Nat.monotone_primeCounting (Nat.floor_mono (show W ≤ W + y by linarith))
  have hn : Nat.primeCounting ⌊x + y⌋₊ - Nat.primeCounting ⌊x⌋₊ ≤
      (Nat.primeCounting ⌊W + y⌋₊ - Nat.primeCounting ⌊W⌋₊) + ⌊W⌋₊ := by
    calc
      _ ≤ Nat.primeCounting ⌊x + y⌋₊ := Nat.sub_le _ _
      _ ≤ Nat.primeCounting ⌊W + y⌋₊ :=
        Nat.monotone_primeCounting (Nat.floor_mono (by linarith))
      _ = (Nat.primeCounting ⌊W + y⌋₊ - Nat.primeCounting ⌊W⌋₊) +
          Nat.primeCounting ⌊W⌋₊ := (Nat.sub_add_cancel hm).symm
      _ ≤ _ := Nat.add_le_add_left (primeCounting_le_argument _) _
  have hr : intervalPrimeCount x y ≤ intervalPrimeCount W y + (⌊W⌋₊ : ℝ) := by
    unfold intervalPrimeCount
    exact_mod_cast hn
  exact hr.trans (add_le_add_left (Nat.floor_le hW) _)

end BrunTitchmarsh
