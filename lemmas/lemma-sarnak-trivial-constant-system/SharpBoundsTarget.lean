import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Constant Dynamical System (T = id, f ≡ 1) Reduces Sarnak's Conjecture to PNT (M(N)/N → 0) (`lemma-sarnak-trivial-constant-system`):
    Certifies the uniform triangle bound for the 1-point zero-entropy system where Sarnak's conjecture coincides with M(N) = o(N). -/
def lemma_sarnak_trivial_constant_system_spec : Prop :=
  ∀ (μ : ℕ → ℝ) (N : ℕ), (∀ n, |μ n| ≤ 1) → 1 ≤ N →
    |(∑ n ∈ Finset.Icc 1 N, μ n) / (N : ℝ)| ≤ 1

theorem target_lemma : lemma_sarnak_trivial_constant_system_spec := by
  intro μ N hμ hN
  have hp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, |μ n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun n _ => hμ n
    _ = _ := by simp [Nat.card_Icc]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
