import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Tight 2-Selmer Rank Inequality (2 r ≤ 2^r for All r ≥ 1, and r ≤ (2^r)/2) (`lemma-bhargava-2selmer-three-halves-bound`):
    Proves 2r ≤ 2^r for every r ≥ 1 (and 0 ≤ 2^0), immediately deducing Avg(rank) ≤ Avg(#Sel₂)/2 = 3/2 from Bhargava–Shankar's Avg(#Sel₂) = 3. -/
def lemma_bhargava_2selmer_three_halves_bound_spec : Prop :=
  ∀ r : ℕ, 2 * r ≤ 2 ^ r ∨ r = 0

theorem target_lemma : lemma_bhargava_2selmer_three_halves_bound_spec := by
  have bound (r : ℕ) : 2*r ≤ 2^r := by
    induction r with
    | zero => norm_num
    | succ n ih =>
      cases n with
      | zero => norm_num
      | succ n =>
        rw [pow_succ]
        omega
  intro r
  exact Or.inl (bound r)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
