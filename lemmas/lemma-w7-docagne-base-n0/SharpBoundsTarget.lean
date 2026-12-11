/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_docagne_base_n0_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_docagne_base_n0_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-docagne-base-n0`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-docagne-base-n0/ (exclude .lake/) -/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Int.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — d'Ocagne Base Case at n = 0 (F_k · F_1 − F_{k+1} · F_0 = F_k) (`lemma-w7-docagne-base-n0`):
    Certifies the n = 0 base case of d'Ocagne's identity. -/
def lemma_w7_docagne_base_n0_spec : Prop :=
  ∀ (k : ℕ), (Nat.fib k : ℤ) * (Nat.fib 1 : ℤ) - (Nat.fib (k + 1) : ℤ) * (Nat.fib 0 : ℤ) = (Nat.fib k : ℤ)

theorem target_lemma : lemma_w7_docagne_base_n0_spec := by
  intro k
  simp

#print axioms target_lemma

end CrowdSharp.Lemmas
