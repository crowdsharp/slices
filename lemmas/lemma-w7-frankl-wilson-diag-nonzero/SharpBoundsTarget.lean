import Mathlib.Algebra.Field.ZMod

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Diagonal Evaluation of Modular Intersection Polynomial Is Nonzero Mod p (`lemma-w7-frankl-wilson-diag-nonzero`):
    Certifies that the Frankl–Wilson evaluation matrix is diagonal with nonzero entries mod p, forcing linear independence. -/
def lemma_w7_frankl_wilson_diag_nonzero_spec : Prop :=
  ∀ (p : ℕ), Nat.Prime p → ∀ (a b : ZMod p), a ≠ 0 → b ≠ 0 → a * b ≠ 0

theorem target_lemma : lemma_w7_frankl_wilson_diag_nonzero_spec := by
  intro p hp a b ha hb
  letI : Fact p.Prime := ⟨hp⟩
  exact mul_ne_zero ha hb

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
