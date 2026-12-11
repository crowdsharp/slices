import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

/-!
# Langlands–Tunnell Solvable Group Order: |S₄| = 24 < 60 = |A₅|
CrowdSharp Structural Lemma `lemma-lang-artin-solvable-s4-order-24` (Langlands Program — `summit-artin-holomorphy-l-functions`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-lang-artin-solvable-s4-order-24`. -/
def lang_artin_solvable_s4_order_24 : Prop :=
  Nat.factorial 4 = 24 ∧ Nat.factorial 5 / 2 = 60 ∧ 24 < 60

theorem target_lemma : lang_artin_solvable_s4_order_24 := by
  norm_num [lang_artin_solvable_s4_order_24, Nat.factorial]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
