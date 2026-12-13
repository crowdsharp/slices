import ZaunerSicPovmDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.Basic

namespace ZaunerSicPovmDag.WelchSecondFramePotentialFloorWitness

open Specs

theorem welch_frame_potential_sic_ok : WelchSecondFramePotentialFloorWitnessSpec := by
  classical
  intro d v hd hv
  let K (i j : Fin (d ^ 2)) : ℝ :=
    (‖∑ k : Fin d, (starRingEnd ℂ (v i k)) * (v j k)‖ ^ 2) ^ 2
  have hdiag (i : Fin (d ^ 2)) : K i i = 1 := by
    have ht : (∑ k : Fin d, (starRingEnd ℂ (v i k)) * v i k) = (1 : ℂ) := by
      simp_rw [Complex.conj_mul', ← Complex.ofReal_pow]
      rw [← Complex.ofReal_sum, hv.1 i, Complex.ofReal_one]
    simp [K, ht]
  have hrow (i : Fin (d ^ 2)) :
      (∑ j : Fin (d ^ 2), K i j) =
        ((d ^ 2 - 1 : ℕ) : ℝ) * (1 / ((d : ℝ) + 1)) ^ 2 + 1 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag i]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => (1 / ((d : ℝ) + 1)) ^ 2) (fun j hj =>
      congrArg (fun x : ℝ => x ^ 2) (hv.2 i j (Finset.ne_of_mem_erase hj).symm))]
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hdpos : 0 < (d : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  change (∑ i : Fin (d ^ 2), ∑ j : Fin (d ^ 2), K i j) = _
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one]
  field_simp [hdpos.ne'] <;> ring1

#print axioms welch_frame_potential_sic_ok

end ZaunerSicPovmDag.WelchSecondFramePotentialFloorWitness
