/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w9_big_omega_ge_omega/ -/

import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Finset.Card

namespace CrowdSharp.Lemmas

/-- Total Multiplicity Dominates Distinct Prime Count Ω(n) ≥ ω(n). -/
noncomputable def lemma_w9_big_omega_ge_omega_spec : Prop :=
  ∀ n : ℕ, n.primeFactors.card ≤ (Nat.primeFactorsList n).length

theorem target_lemma : lemma_w9_big_omega_ge_omega_spec := by
  intro n
  exact List.toFinset_card_le n.primeFactorsList

#print axioms target_lemma

end CrowdSharp.Lemmas
