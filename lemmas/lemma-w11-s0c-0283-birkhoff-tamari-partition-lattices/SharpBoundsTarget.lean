import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0283_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0283_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0283-birkhoff-tamari-partition-lattices`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0283-birkhoff-tamari-partition-lattices/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0283-birkhoff-tamari-partition-lattices`) feeding `summit-birkhoff-tamari-partition-lattices` (Birkhoff Representation, Tamari & Geometric Partition Lattices Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (26, 8)) -/
def w11_s0c_0283_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (26 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (8 : ℝ) * eR i) →
    (34 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (208 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0283_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hL := (h i).1
  have hR := (h i).2
  linarith only [hL, hR]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
