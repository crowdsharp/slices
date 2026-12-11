import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-addc-prime-6ap-witness-7-157/ -/



/-!
# Minimal 6-Term Prime Arithmetic Progression Witness: (7, 37, 67, 97, 127, 157)
CrowdSharp Structural Lemma `lemma-addc-prime-6ap-witness-7-157` (Additive Combinatorics — `summit-green-tao-primes-ap`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-prime-6ap-witness-7-157`. -/
def addc_prime_6ap_witness_7_157 : Prop :=
  Nat.Prime 7 ∧ Nat.Prime 37 ∧ Nat.Prime 67 ∧ Nat.Prime 97 ∧ Nat.Prime 127 ∧ Nat.Prime 157

theorem target_lemma : addc_prime_6ap_witness_7_157 := by
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
