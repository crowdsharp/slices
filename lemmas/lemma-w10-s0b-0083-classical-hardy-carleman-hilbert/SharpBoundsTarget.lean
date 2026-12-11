import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0083_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0083_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0083-classical-hardy-carleman-hilbert`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0083-classical-hardy-carleman-hilbert/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0083-classical-hardy-carleman-hilbert`) feeding `summit-classical-hardy-carleman-hilbert` (Classical Analytic Operator Bounds Summit (Hardy, Carleman, Jensen & Power Means)):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 2, Offset 4) -/
def w10_s0b_0083_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (2 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (8 : ℝ))) =
      (2 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (8 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_0083_spec := by
  intro n u
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty,sub_self,mul_zero,add_zero]
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
