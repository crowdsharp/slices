import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Koebe Function z / (1 − z)² Achieves Exact Equality a_n = n for Every n ≥ 1 (`lemma-bieberbach-koebe-series-coeff`):
    Certifies the algebraic identity (1 − z)² · (∑_{k=1}^n k z^k) = z − (n+1) z^{n+1} + n z^{n+2}, showing the Koebe function attains |a_n| = n. -/
def lemma_bieberbach_koebe_series_coeff_spec : Prop :=
  ∀ (z : ℝ) (n : ℕ),
    (1 - z) ^ 2 * (∑ k ∈ Finset.range (n + 1), (k : ℝ) * z ^ k) =
      z - ((n : ℝ) + 1) * z ^ (n + 1) + (n : ℝ) * z ^ (n + 2)

theorem target_lemma : lemma_bieberbach_koebe_series_coeff_spec := by
  intro z n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    simp only [Nat.cast_succ, pow_succ]
    ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
