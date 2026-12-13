import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_new_059_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_new_059_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-new-059-1-discrete-riccati-lqr-all-horizon-p`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-new-059-1-discrete-riccati-lqr-all-horizon-p/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-059-1-discrete-riccati-lqr-all-horizon-p`) feeding `summit-w9-discrete-riccati-lqr-all-horizon-p-10` (Discrete Algebraic Riccati All-Horizon LQR Bellmann Lower Bound Theorem (Riccati Fixed Point P* = 10)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 33, Offset m = 3) -/
def w9_new_059_1_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((33 : ℝ) * w i + (3 : ℝ))) * (∑ i : Fin n, ((33 : ℝ) * w i + (3 : ℝ)))

theorem target_lemma : w9_new_059_1_spec := by
  intro n w lam hw
  by_cases hn : n = 0
  · subst n
    simp
  let weight (i : Fin n) : ℝ := 33 * w i + 3
  have hpos : ∀ i ∈ Finset.univ, 0 < weight i := by
    intro i _
    have := hw i
    dsimp only [weight]
    positivity
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have ht := Finset.sum_pos hpos Finset.univ_nonempty
  have hh := (div_le_iff₀ ht).1
    (Finset.sq_sum_div_le_sum_sq_div Finset.univ lam hpos)
  exact hh

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
