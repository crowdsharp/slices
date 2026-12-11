import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Ergodic Average of a Constant Function Equals That Constant (`lemma-w7-birkhoff-constant-average`):
    Verifies normalization of the Birkhoff time-average operator. -/
def lemma_w7_birkhoff_constant_average_spec : Prop :=
  ∀ (N : ℕ) (c : ℝ), 0 < N → ((Finset.range N).sum (fun _ => c)) / (N : ℝ) = c

theorem target_lemma : lemma_w7_birkhoff_constant_average_spec := by
  intro N c hN
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Finset.sum_const, Finset.card_range,nsmul_eq_mul]
  field_simp <;> ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
