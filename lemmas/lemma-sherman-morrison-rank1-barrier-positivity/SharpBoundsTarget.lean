import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- BSS Rank-1 PSD Potential Monotonicity Lemma (0 < a ∧ t > 0 ⟹ 1/(a − t) > 1/a on t < a) (`lemma-sherman-morrison-rank1-barrier-positivity`): Establishes the scalar resolvent shift identity underlying Batson–Spielman–Srivastava's upper and lower spectral barrier increments. -/
def lemma_sherman_morrison_rank1_barrier_positivity_spec : Prop :=
  ∀ a t : ℝ, 0 < t → t < a →
    1 / a < 1 / (a - t) ∧ 1 / (a - t) - 1 / a = t / (a * (a - t))

theorem target_lemma : lemma_sherman_morrison_rank1_barrier_positivity_spec := by
  intro a t ht hta
  have hs : 0 < a - t := sub_pos.mpr hta
  have ha : 0 < a := ht.trans hta
  refine ⟨div_lt_div_of_pos_left zero_lt_one hs (by linarith), ?_⟩
  field_simp [ha.ne',hs.ne']
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
