/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-wilson-agoh-giuga/ -/

import Mathlib.NumberTheory.Wilson

namespace CrowdSharp.Lemmas

/-- Wilson's theorem equivalence for all n ≥ 2. -/
def bridge_wilson_equiv_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (Nat.Prime n ↔ ((Nat.factorial (n - 1) : ZMod n) = -1))

theorem target_lemma : bridge_wilson_equiv_spec := by
  intro n hn
  exact Nat.prime_iff_fac_equiv_neg_one (by omega)

#print axioms target_lemma

end CrowdSharp.Lemmas
