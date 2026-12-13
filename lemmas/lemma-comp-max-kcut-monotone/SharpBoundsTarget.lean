import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_comp_max_kcut_monotone_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_comp_max_kcut_monotone_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-comp-max-kcut-monotone`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-comp-max-kcut-monotone/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Random Max-k-Cut Ratio 1 - 1/k Increases With k ≥ 2. -/
noncomputable def lemma_comp_max_kcut_monotone_spec : Prop :=
  ∀ k : ℕ, 2 ≤ k → (1 : ℝ) - 1 / (k : ℝ) < 1 - 1 / ((k + 1 : ℕ) : ℝ)

theorem target_lemma : lemma_comp_max_kcut_monotone_spec := by
  intro k hk
  have hpos : 0 < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hlt : (k : ℝ) < ((k+1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt hpos hlt) _

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
