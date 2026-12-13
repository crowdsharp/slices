import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Quadratic vs Exponential Separation: n² < 2^n for n ≥ 5. -/
noncomputable def lemma_w2_comp_fpt_poly_vs_exp_spec : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ^ 2 < 2 ^ n

theorem target_lemma : lemma_w2_comp_fpt_poly_vs_exp_spec := by
  have aux (m : ℕ) : (m+5)^2 < 2^(m+5) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [show m.succ+5 = m+5+1 by omega, pow_succ (2 : ℕ)]
      have hpoly : (m+5+1)^2 ≤ 2*(m+5)^2 := by
        nlinarith only [Nat.zero_le m, Nat.zero_le (m^2)]
      exact hpoly.trans_lt (by simpa only [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 2))
  intro n hn
  simpa only [Nat.sub_add_cancel hn] using aux (n-5)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
