import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
open scoped Classical
namespace CrowdSharp.Lemmas
def lemma_stein_odd_greedy_two_thirds_4step_witness_spec : Prop :=
  ((2 : ℚ) / 3 = (1 : ℚ) / 3 + (1 : ℚ) / 5 + (1 : ℚ) / 9 + (1 : ℚ) / 45) ∧
  ((1 : ℚ) / 3 - (1 : ℚ) / 5 < (1 : ℚ) / 7)
theorem target_lemma : lemma_stein_odd_greedy_two_thirds_4step_witness_spec := by
  norm_num [lemma_stein_odd_greedy_two_thirds_4step_witness_spec]
#print axioms target_lemma
end CrowdSharp.Lemmas
