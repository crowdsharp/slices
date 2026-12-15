import WelchFrameCoherenceDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped Classical

namespace WelchFrameCoherenceDag.FrameDiagonalCauchySchwarzLowerWitness


theorem frame_diag_cs_lower_ok : WelchFrameCoherenceDag.Specs.FrameDiagonalCauchySchwarzLowerWitnessSpec := by
  intro d N v hd hv
  let e (a : Fin d) := ∑ i : Fin N, (v i a) ^ 2
  have htrace : (∑ a : Fin d, e a) = (N : ℝ) := by
    dsimp only [e]
    rw [Finset.sum_comm]
    simp [hv]
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) e (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    htrace] at hcs
  calc
    _ ≤ ∑ a : Fin d, (e a) ^ 2 := (div_le_iff₀ hd').mpr (by simpa only [mul_comm] using hcs)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a _
      have h := Finset.single_le_sum
        (fun (b : Fin d) (_ : b ∈ Finset.univ) => sq_nonneg (∑ i : Fin N, v i a * v i b))
        (Finset.mem_univ a)
      simpa only [e, pow_two] using h

end WelchFrameCoherenceDag.FrameDiagonalCauchySchwarzLowerWitness
