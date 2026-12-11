import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination

namespace CrowdSharp.Lemmas

/-- Local root count parity for X² + 1 ≡ 0 (mod p): no solutions when p ≡ 3 (mod 4). -/
def bridge_n2_plus_1_mod4_spec : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)], p % 4 = 3 →
    ∀ x : ZMod p, x ^ 2 + 1 ≠ 0

theorem target_lemma : bridge_n2_plus_1_mod4_spec := by
  intro p hp hmod x hx
  apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := x) _ hmod
  linear_combination hx

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
