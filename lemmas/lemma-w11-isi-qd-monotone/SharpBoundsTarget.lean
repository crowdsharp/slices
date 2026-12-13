import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Hypercube ISI Monotonicity ISI(Q_d) ≤ ISI(Q_{d+1}). -/
noncomputable def lemma_w11_isi_qd_monotone_spec : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ^ 2 * 2 ^ (d - 2) ≤ (d + 1) ^ 2 * 2 ^ (d + 1 - 2)

theorem target_lemma : lemma_w11_isi_qd_monotone_spec := by
  intro d _
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ d) 2)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_right (Nat.le_succ d) 2))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
