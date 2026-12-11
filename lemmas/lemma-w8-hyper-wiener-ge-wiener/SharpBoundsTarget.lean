import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Path Hyper-Wiener Dominates Wiener Index WW(P_n) ≥ W(P_n). -/
noncomputable def lemma_w8_hyper_wiener_ge_wiener_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → (n * (n ^ 2 - 1)) / 6 ≤ (n * (n ^ 2 - 1) * (n + 2)) / 24

theorem target_lemma : lemma_w8_hyper_wiener_ge_wiener_spec := by
  intro n hn
  let a := n * (n ^ 2 - 1)
  change a / 6 ≤ a * (n+2) / 24
  apply (Nat.le_div_iff_mul_le (by decide)).2
  calc
    a / 6 * 24 = (a / 6 * 6) * 4 := by ring
    _ ≤ a * 4 := Nat.mul_le_mul_right 4 (Nat.div_mul_le_self a 6)
    _ ≤ a * (n+2) := Nat.mul_le_mul_left a (by omega)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
