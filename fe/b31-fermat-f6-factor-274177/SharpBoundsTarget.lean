/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fe/b31-fermat-f6-factor-274177/ (exclude .lake/) -/

import Mathlib.NumberTheory.Fermat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Smallest prime factor `p ≤ C` of `F₆ = 2^{2^6} + 1` (`C = 274177` exact, Landry 1880). -/
def target_pred (C : ℝ) : Prop :=
  ¬ Nat.Prime (2 ^ (2 ^ 6) + 1) ∧ ∃ p : ℕ, Nat.Prime p ∧ p ∣ (2 ^ (2 ^ 6) + 1) ∧ (p : ℝ) ≤ C

set_option maxRecDepth 4000 in
theorem target_bound : target_pred 274177 := by
  have hp : Nat.Prime 274177 := by norm_num
  have hd : 274177 ∣ (2 ^ (2 ^ 6) + 1 : ℕ) := by decide
  refine ⟨?_, 274177, hp, hd, by norm_num⟩
  intro h
  exact hp.ne_one ((Nat.prime_def_lt.mp h).2 _ (by decide) hd)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
