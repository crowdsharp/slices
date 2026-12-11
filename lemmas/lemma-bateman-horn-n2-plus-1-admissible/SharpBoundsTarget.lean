import Mathlib.Data.Nat.Prime.Defs

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Admissibility of f(n) = n² + 1: For Every Prime p, n = 0 Gives p ∤ (0² + 1) (`lemma-bateman-horn-n2-plus-1-admissible`):
    Certifies that f(n) = n² + 1 has no fixed prime divisor (ω_f(p) ≤ 2 < p for p ≥ 3 and ω_f(2) = 1 < 2), ensuring a positive Bateman–Horn constant. -/
def lemma_bateman_horn_n2_plus_1_admissible_spec : Prop :=
  ∀ p : ℕ, Nat.Prime p → ¬ (p ∣ (0 ^ 2 + 1))

theorem target_lemma : lemma_bateman_horn_n2_plus_1_admissible_spec := by
  intro p hp hd
  have h : p ∣ 1 := by simpa using hd
  exact hp.ne_one (Nat.dvd_one.mp h)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
