/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0174_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0174_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0174-cutting-planes-pc-ips-vpvnp`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0174-cutting-planes-pc-ips-vpvnp/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0174-cutting-planes-pc-ips-vpvnp`) feeding `summit-cutting-planes-pc-ips-vpvnp` (Cutting Planes, Polynomial Calculus, Nullstellensatz & IPS-to-VP≠VNP Summit):
    Finite-Alphabet Weighted χ²-Divergence Non-Negativity & Variance Identity (Scale α = 27/6) -/
def w9_s0_0174_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < q i) →
    (∑ i : Fin n, p i) = (∑ i : Fin n, q i) →
    0 ≤ (∑ i : Fin n, ((27 : ℝ) * (p i - q i)) ^ 2 / ((6 : ℝ) * q i))

theorem target_lemma : w9_s0_0174_spec := by
  intro n p q hq _
  exact Finset.sum_nonneg (fun i _ =>
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hq i).le))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
