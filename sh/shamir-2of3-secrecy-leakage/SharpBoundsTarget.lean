import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Shamir (2, n)-Threshold 1-Share Statistical Leakage Advantage (`shamir-2of3-secrecy-leakage`):
    Exact zero statistical distinguishing advantage C = 0 for a single Shamir (2, n) share. -/
def Shamir2of3SecrecyLeakageBound (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (p : ℕ) [Fact (Nat.Prime p)] (s₀ s₁ x y : ZMod p),
    x ≠ 0 →
    |(((Finset.univ.filter (fun a : ZMod p => s₀ + a * x = y)).card : ℝ) -
      ((Finset.univ.filter (fun a : ZMod p => s₁ + a * x = y)).card : ℝ)) / (p : ℝ)| ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : Shamir2of3SecrecyLeakageBound (0) := by
  refine ⟨le_rfl,?_⟩
  intro p inst s t x y hx
  have he (r : ZMod p) : Finset.univ.filter (fun a : ZMod p => r+a*x=y) = {(y-r)/x} := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,eq_div_iff hx]
    exact eq_sub_iff_add_eq'.symm
  simp [he]
end SharpBounds

#print axioms SharpBounds.target_bound
