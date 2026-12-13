/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0787_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0787_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0787-cutting-planes-pc-ips-vpvnp`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0787-cutting-planes-pc-ips-vpvnp/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0787-cutting-planes-pc-ips-vpvnp`) feeding `summit-cutting-planes-pc-ips-vpvnp` (Cutting Planes, Polynomial Calculus, Nullstellensatz & IPS-to-VP≠VNP Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (9/30, 21/30)) -/
def w12_s0d_0787_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((9 : ℝ) / (30 : ℝ)) * (u i) ^ 2 + ((21 : ℝ) / (30 : ℝ)) * (v i) ^ 2 -
      (((9 : ℝ) / (30 : ℝ)) * u i + ((21 : ℝ) / (30 : ℝ)) * v i) ^ 2)) =
      ((189 : ℝ) / (900 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0787_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
