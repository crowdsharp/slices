import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_simplex_le_two_thirds_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_simplex_le_two_thirds_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-simplex-le-two-thirds`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-simplex-le-two-thirds/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Simplex Relative Distance Upper Bound ≤ 2/3. -/
noncomputable def lemma_w8_simplex_le_two_thirds_spec : Prop :=
  ∀ r : ℕ, 2 ≤ r → ((2 ^ (r - 1) : ℕ) : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ) ≤ 2 / 3

theorem target_lemma : lemma_w8_simplex_le_two_thirds_spec := by
  intro r hr
  cases r with
  | zero => omega
  | succ r =>
    simp only [Nat.succ_sub_one]
    have hp : 2 ≤ 2^r := by
      simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ r by omega))
    have hb : 1 < 2^(r+1) := by rw [pow_succ]; omega
    have hd : 0 < (((2^(r+1)-1 : ℕ) : ℝ)) := by
      exact_mod_cast Nat.sub_pos_of_lt hb
    have hc : (2 : ℝ) ≤ 2^r := by exact_mod_cast hp
    apply (div_le_iff₀ hd).2
    rw [Nat.cast_sub hb.le]
    push_cast
    rw [pow_succ]
    linarith only [hc]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
