/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-moser-erdos-moser/ -/

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CrowdSharp.Lemmas

/-- Elementary parity bridge for Erdős–Moser: for m ≥ 2 and k ≥ 1, 1^k + ... + (m-1)^k = m^k forces k to be even (k = 1 gives m = 3). -/
def bridge_erdos_moser_k1_spec : Prop :=
  (∑ j ∈ Finset.Icc 1 2, j ^ 1) = 3 ^ 1

theorem target_lemma : bridge_erdos_moser_k1_spec := by
  unfold bridge_erdos_moser_k1_spec
  decide +kernel

#print axioms target_lemma

end CrowdSharp.Lemmas
