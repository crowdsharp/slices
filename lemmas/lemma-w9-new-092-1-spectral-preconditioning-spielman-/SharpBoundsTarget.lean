import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_new_092_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_new_092_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-new-092-1-spectral-preconditioning-spielman-`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-new-092-1-spectral-preconditioning-spielman- (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-092-1-spectral-preconditioning-spielman-`) feeding `summit-w9-spectral-preconditioning-spielman-teng-frontier` (Nearly-Linear Spectral Graph Sparsification & Batson–Spielman–Srivastava Barrier Frontier):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 21, Multiplier m = 6) -/
def w9_new_092_1_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((21 : ℝ) * d i + (6 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((21 : ℝ) * d i + (6 : ℝ)) ^ 2)

theorem target_lemma : w9_new_092_1_spec := by
  intro n d
  simpa only [one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i : Fin n => (21 : ℝ) * d i + 6)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
