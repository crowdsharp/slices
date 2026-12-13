import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Hypercube Identity 2 M₂(Q_d) = F(Q_d). -/
noncomputable def lemma_w9_second_zagreb_qd_half_f_spec : Prop :=
  ∀ d : ℕ, 1 ≤ d → 2 * (d ^ 3 * 2 ^ (d - 1)) = d ^ 3 * 2 ^ d

theorem target_lemma : lemma_w9_second_zagreb_qd_half_f_spec := by
  intro d hd
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
