/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0043_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0043_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0043-rotas-basis-conjecture`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0043-rotas-basis-conjecture/ (exclude .lake/) -/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0043-rotas-basis-conjecture`) feeding `summit-rotas-basis-conjecture` (Rota's Basis Conjecture (n Disjoint Transversal Bases from n Bases of ℝ^n)):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (3, 3)) -/
def w12_s0d_0043_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((3 : ℝ) * u i + (3 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((3 : ℝ) * u i - (3 : ℝ) * v i) ^ 2) =
      (18 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (18 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0043_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
