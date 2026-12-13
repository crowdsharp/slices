import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

namespace CrowdSharp.Lemmas

/-- Singer Cyclic Difference Sets in ZMod 7 and ZMod 13 -/
noncomputable def lem_b73_singer_diff_7_13_spec : Prop :=
  (let D7 : Finset (ZMod 7) := {1, 2, 4}
   (((D7.product D7).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2)).card = 6) ∧
  (let D13 : Finset (ZMod 13) := {0, 1, 3, 9}
   (((D13.product D13).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2)).card = 12)

theorem target_lemma : lem_b73_singer_diff_7_13_spec := by
  unfold lem_b73_singer_diff_7_13_spec
  constructor <;> decide +kernel

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
