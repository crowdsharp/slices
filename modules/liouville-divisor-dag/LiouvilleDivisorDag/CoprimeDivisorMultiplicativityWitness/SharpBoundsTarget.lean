import LiouvilleDivisorDag.Specs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
namespace LiouvilleDivisorDag.CoprimeDivisorMultiplicativityWitness
open LiouvilleDivisorDag.Specs ArithmeticFunction
theorem coprime_multiplicativity_ok : CoprimeDivisorMultiplicativityWitnessSpec := by
  intro a b _ _ hab
  have hσ : (sigma 0).IsMultiplicative := isMultiplicative_sigma
  have hpow : ((sigma 0).ppow 3).IsMultiplicative := hσ.ppow
  have h₁ := (hpow.mul isMultiplicative_zeta).map_mul_of_coprime hab
  have h₂ := (hσ.mul isMultiplicative_zeta).map_mul_of_coprime hab
  exact ⟨by simpa only [mul_zeta_apply, ppow_apply (by omega : 0 < (3 : ℕ)),
      sigma_zero_apply, tauNat] using h₁,
    by simpa only [mul_zeta_apply, sigma_zero_apply, tauNat] using h₂⟩
#print axioms coprime_multiplicativity_ok
end LiouvilleDivisorDag.CoprimeDivisorMultiplicativityWitness
