import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bounded Prime Gaps Landmark Lemma — Maynard–Tao Sieve Positivity Criterion (S₂ − S₁ > 0 Forces ≥ 2 Primes in Some n + H) (`lemma-bpg-sieve-positivity-implies-two-primes`):
    Core pigeonhole step of the GPY / Maynard–Tao method: if a nonnegative sieve weight w(n) makes the weighted prime-count excess strictly positive on an interval I, at least one shift n + H contains two distinct primes. -/
def sieve_positivity_implies_two_primes : Prop :=
  ∀ (I H : Finset ℕ) (w : ℕ → ℝ),
    (∀ n ∈ I, 0 ≤ w n) →
    0 < I.sum (fun n => w n * (((H.filter (fun h => Nat.Prime (n + h))).card : ℝ) - 1)) →
    ∃ n ∈ I, 2 ≤ (H.filter (fun h => Nat.Prime (n + h))).card

theorem target_lemma : sieve_positivity_implies_two_primes := by
  intro I H w hw hsum
  by_contra! h
  exact (Finset.sum_nonpos fun n hn => by
    have hc : ((H.filter (fun a => Nat.Prime (n + a))).card : ℝ) ≤ 1 := by
      exact_mod_cast Nat.le_of_lt_succ (h n hn)
    exact mul_nonpos_of_nonneg_of_nonpos (hw n hn) (sub_nonpos.mpr hc)).not_gt hsum

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
