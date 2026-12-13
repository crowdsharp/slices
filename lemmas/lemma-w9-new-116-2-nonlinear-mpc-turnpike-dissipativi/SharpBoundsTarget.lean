import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_new_116_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_new_116_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-new-116-2-nonlinear-mpc-turnpike-dissipativi`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-new-116-2-nonlinear-mpc-turnpike-dissipativi/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-116-2-nonlinear-mpc-turnpike-dissipativi`) feeding `summit-w9-nonlinear-mpc-turnpike-dissipativity-frontier` (Economic Model Predictive Control Exponential Turnpike & Dissipativity Constant Frontier):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 20, Offset m = 8) -/
def w9_new_116_2_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((20 : ℝ) * w i + (8 : ℝ))) * (∑ i : Fin n, ((20 : ℝ) * w i + (8 : ℝ)))

theorem target_lemma : w9_new_116_2_spec := by
  intro n w lam hw
  by_cases hn : n = 0
  · subst n
    simp
  let weight (i : Fin n) : ℝ := 20 * w i + 8
  have hpos : ∀ i ∈ Finset.univ, 0 < weight i := by
    intro i _
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg 20) (hw i))
      (Nat.cast_pos.mpr (by decide : 0 < (8 : ℕ)))
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have ht := Finset.sum_pos hpos Finset.univ_nonempty
  exact (div_le_iff₀ ht).1
    (Finset.sq_sum_div_le_sum_sq_div Finset.univ lam hpos)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
