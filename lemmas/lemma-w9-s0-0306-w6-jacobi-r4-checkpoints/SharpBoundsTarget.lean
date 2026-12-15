import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0306_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0306_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0306-w6-jacobi-r4-checkpoints`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0306-w6-jacobi-r4-checkpoints/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0306-w6-jacobi-r4-checkpoints`) feeding `summit-w6-jacobi-r4-checkpoints` (Jacobi Four-Square Representation Count r₄(n) = 8∑_{d|n, 4∤d} d Summit):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 11, Offset m = 10) -/
def w9_s0_0306_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((11 : ℝ) * w i + (10 : ℝ))) * (∑ i : Fin n, ((11 : ℝ) * w i + (10 : ℝ)))

theorem target_lemma : w9_s0_0306_spec := by
  intro n w lam hw
  by_cases hn : n = 0
  · subst n
    simp
  let weight (i : Fin n) : ℝ := 11 * w i + 10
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
