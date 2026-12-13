import EffectiveAbcDag.Specs
import Mathlib.Data.Nat.Factorization.Basic

namespace EffectiveAbcDag.SquarefreeSumEliminator

theorem squarefree_sum_abc_ok : Specs.SquarefreeSumEliminatorSpec := by
  intro ε hε a b c ha hb hsum _ hrad
  have hc : 0 < c := by omega
  have habc : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hc
  have hsub : c.primeFactors ⊆ (a * b * c).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left c (a * b)) habc.ne'
  have hdvd : c ∣ Specs.natRad (a * b * c) := by
    conv_lhs => rw [← hrad]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hpos : 0 < Specs.natRad (a * b * c) := by
    unfold Specs.natRad
    exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hle : (c : ℝ) ≤ (Specs.natRad (a * b * c) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hpos hdvd
  have hone : (1 : ℝ) ≤ (Specs.natRad (a * b * c) : ℝ) := by exact_mod_cast hpos
  rw [one_mul]
  refine hle.trans ?_
  simpa using Real.rpow_le_rpow_of_exponent_le hone (show (1 : ℝ) ≤ 1 + ε by linarith)

end EffectiveAbcDag.SquarefreeSumEliminator
