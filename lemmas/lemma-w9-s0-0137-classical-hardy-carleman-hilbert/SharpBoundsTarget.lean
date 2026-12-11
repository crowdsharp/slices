import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0137_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0137_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0137-classical-hardy-carleman-hilbert`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0137-classical-hardy-carleman-hilbert/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0137-classical-hardy-carleman-hilbert`) feeding `summit-classical-hardy-carleman-hilbert` (Classical Analytic Operator Bounds Summit (Hardy, Carleman, Jensen & Power Means)):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (27, 5)) -/
def w9_s0_0137_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((27 : ℝ) * u i + (5 : ℝ) * v i) ^ 2 + ((27 : ℝ) * u i - (5 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((729 : ℝ) * (u i) ^ 2 + (25 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_0137_spec := by
  intro d u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
