import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0726_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0726_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0726-w16-hurwitz-5-1-sq-asymp`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0726-w16-hurwitz-5-1-sq-asymp/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0726-w16-hurwitz-5-1-sq-asymp`) feeding `summit-w16-hurwitz-5-1-sq-asymp` (Hurwitz ζ(2, 1/5) Partial Sums Asymptotic Horizon Summit):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 24, Offset m = 2) -/
def w9_s0_0726_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((24 : ℝ) * w i + (2 : ℝ))) * (∑ i : Fin n, ((24 : ℝ) * w i + (2 : ℝ)))

theorem target_lemma : w9_s0_0726_spec := by
  intro n w lam hw
  by_cases hn : n = 0
  · subst n
    simp
  let weight (i : Fin n) : ℝ := 24 * w i + 2
  have hpos : ∀ i ∈ Finset.univ, 0 < weight i := by
    intro i _
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg 24) (hw i))
      (Nat.cast_pos.mpr (by decide : 0 < (2 : ℕ)))
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have ht := Finset.sum_pos hpos Finset.univ_nonempty
  exact (div_le_iff₀ ht).1
    (Finset.sq_sum_div_le_sum_sq_div Finset.univ lam hpos)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
