import EffectiveAbcDag.Specs
import Mathlib.Data.Nat.Factorization.Basic

namespace EffectiveAbcDag.NonSquarefreeTargetGate

theorem non_squarefree_abc_gate_ok : Specs.NonSquarefreeTargetGateSpec := by
  intro _ squarefreeSum _ remainder ε hε
  obtain ⟨K, hK, hrest⟩ := remainder ε hε
  refine ⟨max 1 K, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro a b c ha hb hsum hgcd
  have hc : 0 < c := by omega
  have hdvd : Specs.natRad c ∣ c := Nat.prod_primeFactors_dvd c
  have hrad : Specs.natRad c ≤ c := Nat.le_of_dvd hc hdvd
  change (c : ℝ) ≤ max 1 K * ((Specs.natRad (a * b * c) : ℝ) ^ (1 + ε))
  have hp : 0 ≤ (Specs.natRad (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases lt_or_eq_of_le hrad with h | h
  · exact (hrest a b c ha hb hsum hgcd h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
  · exact (squarefreeSum ε hε a b c ha hb hsum hgcd h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)

end EffectiveAbcDag.NonSquarefreeTargetGate
