import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_new_101_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_new_101_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-new-101-1-explicit-riemann-zeta-subconvexity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-new-101-1-explicit-riemann-zeta-subconvexity/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-101-1-explicit-riemann-zeta-subconvexity`) feeding `summit-w9-explicit-riemann-zeta-subconvexity-weyl-frontier` (Explicit Critical-Line Subconvexity Constant |ζ(1/2 + it)| ≤ C·t^{13/84+ε} Frontier):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 11, Offset m = 7) -/
def w9_new_101_1_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((11 : ℝ) * w i + (7 : ℝ))) * (∑ i : Fin n, ((11 : ℝ) * w i + (7 : ℝ)))

theorem target_lemma : w9_new_101_1_spec := by
  intro n w lam hw
  by_cases hn : n = 0
  · subst n
    simp
  let weight (i : Fin n) : ℝ := 11 * w i + 7
  have hpos : ∀ i ∈ Finset.univ, 0 < weight i := by
    intro i _
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg 11) (hw i))
      (Nat.cast_pos.mpr (by decide : 0 < (7 : ℕ)))
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have ht := Finset.sum_pos hpos Finset.univ_nonempty
  exact (div_le_iff₀ ht).1
    (Finset.sq_sum_div_le_sum_sq_div Finset.univ lam hpos)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
