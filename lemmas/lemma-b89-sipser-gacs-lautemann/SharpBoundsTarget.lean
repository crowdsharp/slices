import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b89_sipser_gacs_lautemann_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b89_sipser_gacs_lautemann_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b89-sipser-gacs-lautemann`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b89-sipser-gacs-lautemann/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Sipser–Gács–Lautemann Random-Shift Covering Lemma: Places all bounded-error randomized algorithms inside the 2nd level of PH. -/
noncomputable def lemma_b89_sipser_gacs_lautemann_spec : Prop :=
  ∀ (m : ℕ) (A : Finset (Fin m)), 1 ≤ m → A.Nonempty → (A.card : ℝ) / (m : ℝ) ≤ 1

theorem target_lemma : lemma_b89_sipser_gacs_lautemann_spec := by
  intro m A hm _
  have hA : A.card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  exact (div_le_one hm0).2 (by exact_mod_cast hA)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
