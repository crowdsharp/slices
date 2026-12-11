import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Defs
open scoped Classical
namespace CrowdSharp.Lemmas
def lemma_kummer_p37_first_irregular_witness_spec : Prop :=
  Nat.Prime 37 ∧ (37 * 37) ∣ (∑ a ∈ Finset.Ico 1 37, a ^ 32)
theorem target_lemma : lemma_kummer_p37_first_irregular_witness_spec := by
  unfold lemma_kummer_p37_first_irregular_witness_spec
  decide +kernel
#print axioms target_lemma
end CrowdSharp.Lemmas
