import Mathlib.Basic.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Completely Multiplicative Prime-Factor Splitting (f(p · m) = f(p) · f(m)) (`lemma-matomaki-radziwill-completely-mult-prime-split`):
    Certifies the algebraic factoring step powering Ramaré's identity for Dirichlet polynomials of multiplicative functions. -/
def lemma_matomaki_radziwill_completely_mult_prime_split_spec : Prop :=
  ∀ (f : ℕ → ℝ), (f 1 = 1 ∧ ∀ a b, f (a * b) = f a * f b) → (∀ n, |f n| ≤ 1) →
    ∀ p m : ℕ, f (p * m) = f p * f m ∧ |f (p * m)| ≤ 1

theorem target_lemma : lemma_matomaki_radziwill_completely_mult_prime_split_spec := by
  intro f h hb p m
  exact ⟨h.2 p m,hb (p*m)⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
