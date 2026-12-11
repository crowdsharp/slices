import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- v_13(13!) = 1 -/
noncomputable def lemma_w13_v13_fact_base_p_spec : Prop :=
  padicValNat 13 (Nat.factorial 13) = 1

theorem target_lemma : lemma_w13_v13_fact_base_p_spec := by
  letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hval : padicValNat 13 (Nat.factorial 13) = 1 := by
    rw [Nat.padicValNat_def,multiplicity_factorial (b:=2) (by decide : Nat.log 13 13 < 2)]
    have hi : Finset.Ico 1 (2:ℕ) = {1} := by decide
    rw [hi]
    norm_num
  exact hval

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
