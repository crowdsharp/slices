/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.mill_bsd_mazur_denom_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : mill_bsd_mazur_denom_bound := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-mill-bsd-mazur-denom-bound`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-mill-bsd-mazur-denom-bound/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Ring.Nat

/-!
# BSD Leading-Term Torsion Denominator Bound: 1 ≤ |E(ℚ)_tors|² ≤ 256
CrowdSharp Structural Lemma `lemma-mill-bsd-mazur-denom-bound` (Millennium Buildup — `summit-bsd-elliptic`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-mill-bsd-mazur-denom-bound`. -/
def mill_bsd_mazur_denom_bound : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ 16 → 1 ≤ t ^ 2 ∧ t ^ 2 ≤ 256

theorem target_lemma : mill_bsd_mazur_denom_bound := by
  intro t hlo hhi
  exact ⟨Nat.pow_le_pow_left hlo 2, Nat.pow_le_pow_left hhi 2⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
