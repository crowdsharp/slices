import Mathlib.Data.Nat.Choose.Bounds

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Erdős–Szekeres Binomial Bound C(2k − 2, k − 1) ≤ 4^{k−1} (`lemma-w7-cgms-erdos-szekeres-pascal`):
    Certifies the classical 4^k diagonal Ramsey upper bound baseline from the binomial theorem. -/
def lemma_w7_cgms_erdos_szekeres_pascal_spec : Prop :=
  ∀ (m : ℕ), Nat.choose (2 * m) m ≤ 4 ^ m

theorem target_lemma : lemma_w7_cgms_erdos_szekeres_pascal_spec := by
  intro m
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  exact Nat.choose_le_two_pow (2 * m) m

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
