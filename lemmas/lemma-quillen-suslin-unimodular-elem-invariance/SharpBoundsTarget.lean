import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Elementary Column Operation Preserves Unimodularity of (a, b) (`lemma-quillen-suslin-unimodular-elem-invariance`):
    Certifies that adding a multiple of column 1 to column 2 preserves the unimodularity certificate in any commutative ring. -/
def lemma_quillen_suslin_unimodular_elem_invariance_spec : Prop :=
  ∀ (R : Type) [CommRing R] (a b u v c : R),
    a * u + b * v = 1 → a * (u - c * v) + (b + c * a) * v = 1

theorem target_lemma : lemma_quillen_suslin_unimodular_elem_invariance_spec := by
  intro R _ a b u v c h
  calc
    _ = a*u+b*v := by ring
    _ = 1 := h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
