/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-erdos-straus-modular-filter/ -/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas



/-- Explicit algebraic Erdős–Straus identity for all primes p ≡ 3 (mod 4): 4/p = 1/((p+1)/4) + 1/(p(p+1)/4 + 1) + ... -/
def bridge_erdos_straus_mod4_spec : Prop :=
  ∀ (k : ℕ),
    let p : ℚ := (4 * k + 3 : ℕ)
    let a : ℚ := (k + 1 : ℕ)
    (4 : ℚ) / p = 1 / a + 1 / (p * a)

theorem target_lemma : bridge_erdos_straus_mod4_spec := by
  intro k
  dsimp
  push_cast
  field_simp <;> ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
