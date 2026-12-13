import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Complete-Graph ISI Positivity for n ≥ 2. -/
noncomputable def lemma_w11_isi_kn_pos_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → 0 < ((n * (n - 1) ^ 2 : ℕ) : ℝ) / 4

theorem target_lemma : lemma_w11_isi_kn_pos_spec := by
  intro n hn
  have h : 0 < n * (n-1)^2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  exact div_pos (Nat.cast_pos.mpr h) (by norm_num)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
