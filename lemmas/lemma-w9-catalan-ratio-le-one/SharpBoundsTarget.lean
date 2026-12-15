import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w9_catalan_ratio_le_one_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w9_catalan_ratio_le_one_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-catalan-ratio-le-one`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-catalan-ratio-le-one/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Normalized Catalan Sub-Unit Bound C_n / 4^n ≤ 1. -/
noncomputable def lemma_w9_catalan_ratio_le_one_spec : Prop :=
  ∀ n : ℕ, ((Nat.choose (2 * n) n / (n + 1) : ℕ) : ℝ) / ((4 ^ n : ℕ) : ℝ) ≤ 1

theorem target_lemma : lemma_w9_catalan_ratio_le_one_spec := by
  intro n
  have h : (2*n).choose n ≤ 4^n := by
    have hpower : (2 : ℕ)^(2*n) = 4^n := by rw [pow_mul]; norm_num
    exact hpower ▸ Nat.choose_le_two_pow (2*n) n
  have hc := (Nat.div_le_self ((2*n).choose n) (n+1)).trans h
  have hd : 0 < ((4^n : ℕ) : ℝ) := by positivity
  exact (div_le_iff₀ hd).mpr (by rw [one_mul]; exact_mod_cast hc)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
