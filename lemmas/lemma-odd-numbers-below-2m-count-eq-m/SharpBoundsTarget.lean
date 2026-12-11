/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_odd_numbers_below_2m_count_eq_m_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_odd_numbers_below_2m_count_eq_m_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-odd-numbers-below-2m-count-eq-m`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-odd-numbers-below-2m-count-eq-m/ (exclude .lake/) -/

import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Exact Count of Odd Natural Numbers Below 2m (|{k < 2m : k % 2 = 1}| = m) (`lemma-odd-numbers-below-2m-count-eq-m`): Proves that {0, …, 2m − 1} contains exactly m odd integers, giving an immediate elementary cap φ(2m) ≤ m. -/
def lemma_odd_numbers_below_2m_count_eq_m_spec : Prop :=
  ∀ m : ℕ, ((Finset.range (2 * m)).filter (fun k => k % 2 = 1)).card = m

private theorem odd_count (m : ℕ) :
    ((Finset.range (2*m)).filter (fun k => k%2=1)).card = m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2*(m+1)=2*m+1+1 by omega, Finset.range_add_one, Finset.range_add_one]
      rw [Finset.filter_insert, Finset.filter_insert]
      have ho : (2*m+1)%2=1 := by omega
      have he : ¬ (2*m)%2=1 := by omega
      rw [if_pos ho, if_neg he, Finset.card_insert_of_notMem]
      · rw [ih]
      · simp

theorem target_lemma : lemma_odd_numbers_below_2m_count_eq_m_spec := by
  exact odd_count

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
