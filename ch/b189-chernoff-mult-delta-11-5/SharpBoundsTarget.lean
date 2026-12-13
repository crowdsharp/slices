import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ch/b189-chernoff-mult-delta-11-5/ (exclude .lake/) -/


namespace SharpBounds

/-- Multiplicative Chernoff Factor at δ = 11/5 (δ = 11/5). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let δ : ℝ := (11 : ℝ) / 5
  Real.exp δ / ((1 + δ) ^ (1 + δ)) ≤ C

theorem target_bound : target_pred (109128437/500000000) := by
  unfold target_pred
  dsimp only
  let a : ℝ := 1+(11:ℝ)/5
  have ha : 0 < a := by norm_num [a]
  change Real.exp ((11:ℝ)/5) / a ^ (1+(11:ℝ)/5) ≤ (109128437/500000000:ℝ)
  have hnon : 0 ≤ Real.exp ((11:ℝ)/5) / a ^ (1+(11:ℝ)/5) := by positivity
  apply (pow_le_pow_iff_left₀ hnon (by norm_num) (show (5:ℕ) ≠ 0 by decide)).mp
  rw [div_pow,← Real.exp_nat_mul,← Real.rpow_mul_natCast ha.le,
    show ((5:ℕ):ℝ)*((11:ℝ)/5)=((11:ℕ):ℝ) by norm_num,
    show (1+(11:ℝ)/5)*((5:ℕ):ℝ)=((16:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,← Real.exp_one_pow]
  refine (div_le_iff₀ (pow_pos ha _)).2 ?_
  exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 11).trans (by norm_num [a])

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
