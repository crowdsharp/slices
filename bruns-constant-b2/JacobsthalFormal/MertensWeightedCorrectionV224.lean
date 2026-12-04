import JacobsthalFormal.PrimePowerCorrectionV28
import JacobsthalFormal.PrimePowerUpperCertificateV215
import JacobsthalFormal.SupportAbelIdentityV215
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Calculus.MeanValue

/-! The convergent higher-prime-power correction for the weighted Mertens
constant. The definition does not assert a pointwise prime-sum asymptotic. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter Set
open scoped BigOperators Topology
noncomputable section

def mertensWeightedCorrection (p : ℕ) : ℝ :=
  if p.Prime then Real.log (p:ℝ)/((p:ℝ)*((p:ℝ)-1)) else 0

theorem mertensWeightedCorrection_nonneg (p : ℕ) : 0 ≤ mertensWeightedCorrection p := by
  unfold mertensWeightedCorrection
  split_ifs with hp
  · have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    exact div_nonneg (Real.log_nonneg hp1.le)
      (mul_nonneg (by linarith) (by linarith))
  · exact le_rfl

theorem mertensWeightedCorrection_prefix (n : ℕ) :
    (∑ p ∈ Finset.range (n+1), mertensWeightedCorrection p) = primePowerCorrection n := by
  simp only [mertensWeightedCorrection, primePowerCorrection, Finset.sum_filter]

theorem mertensWeightedCorrection_summable : Summable mertensWeightedCorrection := by
  apply summable_of_sum_range_le mertensWeightedCorrection_nonneg
    (c := primePowerCorrection 47 + primePowerTailPotential 47)
  intro n
  have h := primePowerCorrection_uniform (by norm_num : 1 ≤ 47) n
  rw [← mertensWeightedCorrection_prefix] at h
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
    (fun p _ _ => mertensWeightedCorrection_nonneg p)).trans h

/-- An infinite-series definition of the classical weighted Mertens constant.
Its identification with an unsmoothed limit is a separate theorem. -/
def mertensWeightedConstant : ℝ :=
  -Real.eulerMascheroniConstant - ∑' p : ℕ, mertensWeightedCorrection p

end
end JacobsthalFormal
