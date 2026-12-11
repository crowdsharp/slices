import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0781-pcp-hastad-ugc-maxcut`) feeding `summit-pcp-hastad-ugc-maxcut` (PCP Theorem, Håstad (7/8, 1/2), Goemans–Williamson & Unique Games Conjecture Summit):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (3, 21)) -/
def w12_s0d_0781_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((3 : ℝ) * u i + (21 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((3 : ℝ) * u i - (21 : ℝ) * v i) ^ 2) =
      (18 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (882 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0781_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
