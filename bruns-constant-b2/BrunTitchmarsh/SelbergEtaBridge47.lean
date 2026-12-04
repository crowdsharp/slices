import BrunTitchmarsh.SelbergEta
import JacobsthalFormal.FastSharpLogV226
import Mathlib.Data.Nat.PrimeFin

namespace BrunTitchmarsh
open JacobsthalFormal
open scoped BigOperators
theorem mertensWeightedCorrection_tsum_primes47 :
    (∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℝ) * ((p : ℝ) - 1))) =
      ∑' p : ℕ, mertensWeightedCorrection p := by
  have h : Function.support mertensWeightedCorrection ⊆ {p : ℕ | p.Prime} := by
    intro p hp
    by_contra h
    have hn : ¬ p.Prime := h
    exact hp (by simp only [mertensWeightedCorrection, if_neg hn])
  have hs := tsum_subtype_eq_of_support_subset h
  convert hs using 1
  apply tsum_congr
  intro p
  simp [mertensWeightedCorrection, p.property]

end BrunTitchmarsh
