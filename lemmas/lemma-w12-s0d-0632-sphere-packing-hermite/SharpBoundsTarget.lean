/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0632_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0632_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0632-sphere-packing-hermite`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0632-sphere-packing-hermite/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0632-sphere-packing-hermite`) feeding `summit-sphere-packing-hermite` (Optimal Lattice Sphere Packings: A_2, D_4, E_8 & Leech):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (18, 17)) -/
def w12_s0d_0632_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((18 : ℝ) * u i + (17 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((18 : ℝ) * u i - (17 : ℝ) * v i) ^ 2) =
      (648 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (578 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0632_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
