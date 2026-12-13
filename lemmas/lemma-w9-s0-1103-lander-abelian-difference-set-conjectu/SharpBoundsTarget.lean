/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1103_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1103_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1103-lander-abelian-difference-set-conjectu`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1103-lander-abelian-difference-set-conjectu/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1103-lander-abelian-difference-set-conjectu`) feeding `summit-lander-abelian-difference-set-conjecture` (Lander's Conjecture (No Abelian (v, k, λ)-Difference Set Has a Prime p Dividing Both v and n = k − λ with Cyclic Sylow p-Subgroup)):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 31, Multiplier m = 12) -/
def w9_s0_1103_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((31 : ℝ) * d i + (12 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((31 : ℝ) * d i + (12 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_1103_spec := by
  intro n d
  let x (i : Fin n) := (31 : ℝ) * d i + 12
  simpa [x, mul_comm] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) x)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
