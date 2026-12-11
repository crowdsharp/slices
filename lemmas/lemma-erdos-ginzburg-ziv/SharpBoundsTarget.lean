/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-erdos-ginzburg-ziv/ -/

import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
import Mathlib.Data.Fintype.Card

namespace CrowdSharp.Lemmas

/-- Erdős–Ginzburg–Ziv theorem: any 2n-1 integers contain n elements summing to 0 mod n. -/
def erdos_ginzburg_ziv_spec : Prop :=
  ∀ (n : ℕ) (a : Fin (2 * n - 1) → ZMod n),
    1 ≤ n →
    ∃ S : Finset (Fin (2 * n - 1)), S.card = n ∧ (∑ i ∈ S, a i) = 0

theorem target_lemma : erdos_ginzburg_ziv_spec := by
  intro n a _
  obtain ⟨S, _, hS, hsum⟩ := ZMod.erdos_ginzburg_ziv (s := Finset.univ) a (by simp)
  exact ⟨S, hS, hsum⟩

#print axioms target_lemma

end CrowdSharp.Lemmas
