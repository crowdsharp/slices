/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w10_hypercube_wiener_pos/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Hypercube Wiener Index Positivity W(Q_d) ≥ 1. -/
noncomputable def lemma_w10_hypercube_wiener_pos_spec : Prop :=
  ∀ d : ℕ, 1 ≤ d → 1 ≤ d * 2 ^ (2 * d - 2)

theorem target_lemma : lemma_w10_hypercube_wiener_pos_spec := by
  intro d hd
  exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (pow_pos (by decide) _))

#print axioms target_lemma

end CrowdSharp.Lemmas
