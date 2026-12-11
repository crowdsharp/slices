import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Path Hyper-Wiener Positivity WW(P_n) ≥ 1 for n ≥ 3. -/
noncomputable def lemma_w8_hyper_wiener_pos_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → 1 ≤ (n * (n ^ 2 - 1) * (n + 2)) / 24

theorem target_lemma : lemma_w8_hyper_wiener_pos_spec := by
  intro n hn
  apply (Nat.le_div_iff_mul_le (by decide)).2
  have hsq : 3 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  have h : 3 * 8 ≤ n * (n ^ 2 - 1) := Nat.mul_le_mul hn (by omega)
  exact le_trans (by decide : 1 * 24 ≤ 3 * 8 * 5) (Nat.mul_le_mul h (by omega))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
