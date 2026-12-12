import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Arithmetic Möbius sum over `Nat.divisors 12` is `0 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 12
  |(∑ d ∈ Nat.divisors n, (ArithmeticFunction.moebius d : ℝ))| ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (0) := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f 12)
    ArithmeticFunction.moebius_mul_coe_zeta
  change (ArithmeticFunction.moebius * _) 12 = (1 : ArithmeticFunction ℤ) 12 at h
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  norm_num at h
  unfold target_pred
  have hr : (∑ d ∈ Nat.divisors 12,(ArithmeticFunction.moebius d:ℝ)) = 0 := by
    exact_mod_cast h
  change |∑ d ∈ Nat.divisors 12,(ArithmeticFunction.moebius d:ℝ)| ≤ 0
  simp [hr]

end SharpBounds

#print axioms SharpBounds.target_bound
