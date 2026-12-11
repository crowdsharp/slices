import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0323-pcp-hastad-ugc-maxcut`) feeding `summit-pcp-hastad-ugc-maxcut` (PCP Theorem, Håstad (7/8, 1/2), Goemans–Williamson & Unique Games Conjecture Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (23, 9)) -/
def w11_s0c_0323_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (23 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (9 : ℝ) * eR i) →
    (32 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (207 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0323_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by linarith [(h i).1,(h i).2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
