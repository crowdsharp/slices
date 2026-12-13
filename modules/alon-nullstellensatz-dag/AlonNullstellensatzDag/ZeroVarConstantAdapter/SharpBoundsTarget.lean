import AlonNullstellensatzDag.Specs
import Mathlib.Algebra.MvPolynomial.Equiv

namespace AlonNullstellensatzDag.ZeroVarConstantAdapter

theorem zero_var_constant_ok : Specs.ZeroVarConstantNonzeroAdapterSpec := by
  intro t P S h
  let s : Fin 0 → ℝ := fun i => i.elim0
  refine ⟨s, fun i => i.elim0, ?_⟩
  have hinj : Function.Injective (MvPolynomial.aeval s : MvPolynomial (Fin 0) ℝ →ₐ[ℝ] ℝ) :=
    (MvPolynomial.aeval_injective_iff_of_isEmpty).2 (by intro x y hxy; simpa using hxy)
  intro he
  have hp : P = 0 := hinj (by simpa using he)
  exact h (by simp [hp])

#print axioms zero_var_constant_ok

end AlonNullstellensatzDag.ZeroVarConstantAdapter
