/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0021_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0021_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0021-farkas-hyperplane-alternative`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0021-farkas-hyperplane-alternative/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0021-farkas-hyperplane-alternative`) feeding `summit-farkas-hyperplane-alternative` (Farkas's Lemma & Gordan–Ville Linear Inequality Theorem of the Alternative):
    Chen–Teboulle Three-Point Euclidean Bregman Identity (Step Ratio 22/2) -/
def w12_s0d_0021_spec : Prop :=
  ∀ (d : ℕ) (x y z : Fin d → ℝ),
    ((22 : ℝ) / (2 : ℝ)) * (∑ i : Fin d, (x i - y i) * (z i - y i)) =
      ((22 : ℝ) / (4 : ℝ)) * ((∑ i : Fin d, (x i - y i) ^ 2) + (∑ i : Fin d, (z i - y i) ^ 2) - (∑ i : Fin d, (x i - z i) ^ 2))

theorem target_lemma : w12_s0d_0021_spec := by
  intro d x y z
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
