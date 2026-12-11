import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Hurwitz Zeta ζ(2, 1/3) Partial Sum Lower Bound by First Term -/
noncomputable def lemma_w13_hurwitz_3_1_sq_ge_t1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (1 : ℝ) / (((3 - 2) : ℝ) ^ 2) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((3 * k - 2) : ℝ) ^ 2)

theorem target_lemma : lemma_w13_hurwitz_3_1_sq_ge_t1_spec := by
  intro n hn
  have h := Finset.single_le_sum (s:=Finset.Icc 1 n) (f:=fun k : ℕ => (1 : ℝ) / (((3 * (k:ℝ) - 2) : ℝ) ^ 2))
    (fun k _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
  simpa only [Nat.cast_one, mul_one] using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
