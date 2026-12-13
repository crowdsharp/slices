import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_new_058_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_new_058_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-new-058-1-discrete-riccati-lqr-all-horizon-p`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-new-058-1-discrete-riccati-lqr-all-horizon-p/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-058-1-discrete-riccati-lqr-all-horizon-p`) feeding `summit-w9-discrete-riccati-lqr-all-horizon-p-9` (Discrete Algebraic Riccati All-Horizon LQR Bellmann Lower Bound Theorem (Riccati Fixed Point P* = 9)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 30, Offset m = 3) -/
def w9_new_058_1_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((30 : ℝ) * w i + (3 : ℝ))) * (∑ i : Fin n, ((30 : ℝ) * w i + (3 : ℝ)))

theorem target_lemma : w9_new_058_1_spec := by
  intro n w lam hw
  by_cases hn : n = 0
  · subst n
    simp
  let weight (i : Fin n) : ℝ := 30 * w i + 3
  have hpos : ∀ i ∈ Finset.univ, 0 < weight i := by
    intro i _
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg 30) (hw i))
      (Nat.cast_pos.mpr (by decide : 0 < (3 : ℕ)))
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have ht := Finset.sum_pos hpos Finset.univ_nonempty
  exact (div_le_iff₀ ht).1
    (Finset.sq_sum_div_le_sum_sq_div Finset.univ lam hpos)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
