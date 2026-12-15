import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_lovasz_odd_cycle_lt_half_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_lovasz_odd_cycle_lt_half_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-lovasz-odd-cycle-lt-half`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-lovasz-odd-cycle-lt-half/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Odd-Cycle Lovász Theta Upper Bound ϑ(C_{2k+1}) < (2k+1)/2. -/
noncomputable def lemma_w6_lovasz_odd_cycle_lt_half_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ c : ℝ, 0 < c → c < 1 → ((n : ℝ) * c) / (1 + c) < (n : ℝ) / 2

theorem target_lemma : lemma_w6_lovasz_odd_cycle_lt_half_spec := by
  intro n hn c hc hc1
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hn)
  apply (div_lt_iff₀ (by linarith only [hc])).2
  nlinarith only [mul_pos hn' (sub_pos.mpr hc1)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
