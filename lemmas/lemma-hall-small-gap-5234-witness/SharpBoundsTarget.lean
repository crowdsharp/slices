import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Classical Small Cube–Square Gap Witness: |5234³ − 378661²| = 17 < √5234 (`lemma-hall-small-gap-5234-witness`):
    Certifies the classical Hall witness x = 5234, y = 378661 with |x³ − y²| = 17 and ratio 17/√5234 ≈ 0.235. -/
def lemma_hall_small_gap_5234_witness_spec : Prop :=
  |(5234 : ℤ) ^ 3 - (378661 : ℤ) ^ 2| = 17 ∧ (17 : ℕ) ^ 2 < 5234

theorem target_lemma : lemma_hall_small_gap_5234_witness_spec := by
  norm_num [lemma_hall_small_gap_5234_witness_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
