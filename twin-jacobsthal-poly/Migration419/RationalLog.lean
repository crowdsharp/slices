import Oppermann.Window1Constants
import Mathlib.Data.Rat.BigOperators

/-! Evaluate the two finite power-series comparisons over ℚ, then transport
them to the original real-valued logarithm theorem. -/
namespace Migration419.RationalLog

def partialSum (z : ℚ) (n : ℕ) : ℚ :=
  Nat.rec (motive := fun _ => ℚ) 0
    (fun k acc => acc + z^(k+1)/((k+1 : ℕ) : ℚ)) n

private theorem cast_partialSum (z : ℚ) (n : ℕ) :
    (Rat.castHom ℝ) (partialSum z n) =
      ∑ k ∈ Finset.range n, (z : ℝ)^(k+1)/((k+1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    change (Rat.castHom ℝ) (partialSum z n + z^(n+1)/((n+1 : ℕ) : ℚ)) = _
    rw [map_add, ih, Finset.sum_range_succ]
    simp

theorem bounds (x L U : ℚ) (n : ℕ)
    (hx : |1-x⁻¹| < 1)
    (hl : L < partialSum (1-x⁻¹) n - |1-x⁻¹|^(n+1)/(1-|1-x⁻¹|))
    (hu : partialSum (1-x⁻¹) n + |1-x⁻¹|^(n+1)/(1-|1-x⁻¹|) < U) :
    (L : ℝ) < Real.log (x : ℝ) ∧ Real.log (x : ℝ) < (U : ℝ) := by
  have hs : ((partialSum (1-x⁻¹) n : ℚ) : ℝ) = _ := cast_partialSum (1-x⁻¹) n
  apply Oppermann.log_bounds_from_series n
  · exact_mod_cast hx
  · have h := (Rat.cast_lt (K := ℝ)).mpr hl
    push_cast at h
    rw [hs] at h
    simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_inv] using h
  · have h := (Rat.cast_lt (K := ℝ)).mpr hu
    push_cast at h
    rw [hs] at h
    simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_inv] using h

end Migration419.RationalLog
