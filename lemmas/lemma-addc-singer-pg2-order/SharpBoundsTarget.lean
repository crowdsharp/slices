import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-addc-singer-pg2-order/ -/



/-!
# Singer Projective Plane Size Formula: q² + q + 1 > (q + 1)² - (q + 1)
CrowdSharp Structural Lemma `lemma-addc-singer-pg2-order` (Additive Combinatorics — `summit-capset-roth-sidon`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-singer-pg2-order`. -/
def addc_singer_pg2_order : Prop :=
  ∀ q : ℕ, q ^ 2 + q + 1 = (q + 1) * q + 1

theorem target_lemma : addc_singer_pg2_order := by
  intro q
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
