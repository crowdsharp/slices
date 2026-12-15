import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_comb_vdw_perm_le_one_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_comb_vdw_perm_le_one_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-comb-vdw-perm-le-one`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-comb-vdw-perm-le-one/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- van der Waerden Bound Lies in (0, 1]: n!/n^n ≤ 1 for n ≥ 1. -/
noncomputable def lemma_w3_comb_vdw_perm_le_one_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (Nat.factorial n : ℝ) / ((n : ℝ) ^ n) ≤ 1

theorem target_lemma : lemma_w3_comb_vdw_perm_le_one_spec := by
  intro n hn
  have hp : 0 < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (by omega)) _
  apply (div_le_iff₀ hp).mpr
  rw [one_mul]
  exact_mod_cast Nat.factorial_le_pow n

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
