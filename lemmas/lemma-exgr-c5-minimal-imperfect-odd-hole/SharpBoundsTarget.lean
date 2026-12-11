import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-exgr-c5-minimal-imperfect-odd-hole/ -/



/-!
# Minimal Berge Obstruction C₅: ω(C₅) = 2 < 3 = χ(C₅) (Smallest Odd Hole)
CrowdSharp Structural Lemma `lemma-exgr-c5-minimal-imperfect-odd-hole` (Extremal & Ramsey Graph Theory — `summit-chudnovsky-strong-perfect-graph`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-c5-minimal-imperfect-odd-hole`. -/
def exgr_c5_minimal_imperfect_odd_hole : Prop :=
  2 < 3 ∧ 2 * 2 < 5

theorem target_lemma : exgr_c5_minimal_imperfect_odd_hole := by
  exact ⟨by decide, by decide⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
