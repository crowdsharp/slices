import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_simplex_gt_half_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_simplex_gt_half_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-simplex-gt-half`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-simplex-gt-half/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Simplex Relative Distance Exceeds Plotkin Half-Barrier. -/
noncomputable def lemma_w8_simplex_gt_half_spec : Prop :=
  ∀ r : ℕ, 2 ≤ r → (1 / 2 : ℝ) < ((2 ^ (r - 1) : ℕ) : ℝ) / ((2 ^ r - 1 : ℕ) : ℝ)

theorem target_lemma : lemma_w8_simplex_gt_half_spec := by
  intro r hr
  cases r with
  | zero => omega
  | succ r =>
    simp only [Nat.succ_sub_one]
    have hp : 0 < 2^r := Nat.pow_pos (by decide)
    have hb : 1 < 2^(r+1) := by rw [pow_succ]; omega
    have hd : 0 < (((2^(r+1)-1 : ℕ) : ℝ)) := by
      exact_mod_cast Nat.sub_pos_of_lt hb
    apply (lt_div_iff₀ hd).2
    rw [Nat.cast_sub hb.le]
    push_cast
    rw [pow_succ]
    linarith

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
