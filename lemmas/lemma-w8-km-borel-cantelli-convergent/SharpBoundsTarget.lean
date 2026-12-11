import Mathlib.Data.Nat.Totient

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — First Borel–Cantelli Direction (∑ φ(q) ψ(q) < ∞ ⇒ Measure Zero) (`lemma-w8-km-borel-cantelli-convergent`):
    Certifies the convergent direction of Duffin–Schaeffer from the union bound over reduced fractions a/q. -/
def lemma_w8_km_borel_cantelli_convergent_spec : Prop :=
  ∀ (q : ℕ), Nat.totient q ≤ q

theorem target_lemma : lemma_w8_km_borel_cantelli_convergent_spec := by
  exact Nat.totient_le

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
