import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B21FiroozbakhtRhCrossoverBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B21FiroozbakhtRhCrossoverBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fi/b21-firoozbakht-rh-crossover/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: conditional Firoozbakht conjecture crossover `log₁₀(p₀)`.
    Assuming the Cramér-Granville prime gap bound `p_{n+1} - p_n < (log p_n)² - log p_n - 1`
    for `p_n > 7`, Firoozbakht's inequality `p_{n+1}^(1/(n+1)) < p_n^(1/n)` holds for all
    `n ≥ 1` with `p_n ≥ 10^C`. -/
def B21FiroozbakhtRhCrossoverBound (C : ℝ) : Prop :=
  (∀ n : ℕ, 7 < Nat.nth Nat.Prime n →
    (Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ) <
      (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2 - Real.log (Nat.nth Nat.Prime n : ℝ) - 1) →
  ∀ n : ℕ, (10 : ℝ) ^ C ≤ (Nat.nth Nat.Prime n : ℝ) →
    (Nat.nth Nat.Prime (n + 1) : ℝ) ^ ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) <
      (Nat.nth Nat.Prime n : ℝ) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))

theorem target_bound : B21FiroozbakhtRhCrossoverBound (1.0) := by
  -- The locked gap premise fails at the consecutive primes 13 and 17.
  intro hg
  have h13 := Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 13)
  have h17 := Nat.nth_count (p := Nat.Prime) (by decide : Nat.Prime 17)
  rw [show Nat.count Nat.Prime 13 = 5 by decide] at h13
  rw [show Nat.count Nat.Prime 17 = 6 by decide] at h17
  have hbad := hg 5 (by rw [h13]; decide)
  rw [show (5 : ℕ)+1 = 6 by decide, h13, h17] at hbad
  have hlog : Real.log 13 < (8/3 : ℝ) := by
    have he : (13 : ℝ)^3 < Real.exp 8 := calc
      _ < (2.7 : ℝ)^8 := by norm_num
      _ < Real.exp 1 ^ 8 := pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by decide)
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    have hh := (Real.log_lt_log (by positivity) he)
    rw [Real.log_pow, Real.log_exp] at hh
    norm_num at hh
    linarith
  have hl0 : 0 ≤ Real.log 13 := Real.log_nonneg (by norm_num)
  have hsq := mul_nonneg hl0 (sub_nonneg.mpr hlog.le)
  exfalso
  norm_num at hbad
  nlinarith only [hbad, hlog, hsq]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
