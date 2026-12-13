import Mathlib.Data.Nat.ModEq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_nt_pyth_leg_div3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_nt_pyth_leg_div3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-nt-pyth-leg-div3`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-nt-pyth-leg-div3/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Every Pythagorean Triple Has a Leg Divisible by 3. -/
noncomputable def lemma_w2_nt_pyth_leg_div3_spec : Prop :=
  ∀ a b c : ℕ, a ^ 2 + b ^ 2 = c ^ 2 → 3 ∣ a ∨ 3 ∣ b

theorem target_lemma : lemma_w2_nt_pyth_leg_div3_spec := by
  intro a b c h
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  by_cases ha : a % 3 = 0
  · exact Or.inl ha
  by_cases hb : b % 3 = 0
  · exact Or.inr hb
  have hsq (m : ℕ) : m ^ 2 % 3 = if m % 3 = 0 then 0 else 1 := by
    rw [Nat.pow_mod]
    have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hm with hm | hm | hm <;> rw [hm] <;> decide
  have hmod := congrArg (fun n : ℕ => n % 3) h
  change (a ^ 2 + b ^ 2) % 3 = c ^ 2 % 3 at hmod
  rw [Nat.add_mod, hsq a, hsq b, hsq c, if_neg ha, if_neg hb] at hmod
  split at hmod <;> omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
