import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0674_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0674_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0674-w16-dedekind-psi3-mid`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0674-w16-dedekind-psi3-mid/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0674-w16-dedekind-psi3-mid`) feeding `summit-w16-dedekind-psi3-mid` (Generalized Dedekind ψ_3(n) Mid-Scale Envelope Summit):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 9, Offset m = 20) -/
def w9_s0_0674_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((9 : ℝ) * w i + (20 : ℝ))) * (∑ i : Fin n, ((9 : ℝ) * w i + (20 : ℝ)))

theorem target_lemma : w9_s0_0674_spec := by
  intro n w lam hw
  by_cases hn : n = 0
  · subst n
    simp
  let weight (i : Fin n) : ℝ := 9 * w i + 20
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
