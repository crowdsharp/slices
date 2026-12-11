import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-azais-power-of-two-choices-load/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Azar–Broder–Karlin–Upfal Power-of-Two-Choices Load Balancing Quadratic-Squaring Recurrence (`summit-azais-power-of-two-choices-load`):
    Yossi Azar, Andrei Broder, Anna Karlin & Eli Upfal (SIAM J. Comput. 1999) discovered that sampling TWO random bins instead of one and placing each ball into the lighter bin squares the tail fraction β_{i+1} ≤ β_i² at every load level i, exponentially collapsing maximum bin load from Θ(ln n / ln ln n) to ln ln n / ln 2 + O(1)!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). -/
def target_conjecture : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (β : ℕ → ℝ),
      β 0 ≤ 1 / 2 →
      (∀ i : ℕ, 0 ≤ β i ∧ β (i + 1) ≤ (β i) ^ 2) →
      ∀ k : ℕ, Real.log (Real.log (n : ℝ) / Real.log 2) / Real.log 2 < (k : ℝ) →
        β k < 1 / (n : ℝ)

theorem target_theorem : target_conjecture := by
  intro n hn β h0 hstep k hk
  have hβ : ∀ i : ℕ, β i ≤ (1/2:ℝ)^(2^i : ℕ) := by
    intro i
    induction i with
    | zero => simpa only [pow_zero, pow_one] using h0
    | succ i ih =>
      rw [pow_succ (2 : ℕ), pow_mul]
      exact (hstep i).2.trans (pow_le_pow_left₀ (hstep i).1 ih 2)
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0:ℝ) < n := zero_lt_one.trans hn1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : 0 < Real.log (n:ℝ) / Real.log 2 := div_pos (Real.log_pos hn1) hlog2
  have hc : Real.log (Real.log (n:ℝ) / Real.log 2) < Real.log ((2:ℝ)^k) := by
    simpa only [Real.log_pow] using (div_lt_iff₀ hlog2).mp hk
  have hx := (Real.log_lt_log_iff hratio (by positivity)).mp hc
  have hlogN : Real.log (n:ℝ) < Real.log ((2:ℝ)^(2^k : ℕ)) := by
    simpa only [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] using (div_lt_iff₀ hlog2).mp hx
  have hpow : (n:ℝ) < (2:ℝ)^(2^k : ℕ) := (Real.log_lt_log_iff hn0 (by positivity)).mp hlogN
  apply (hβ k).trans_lt
  rw [div_pow, one_pow]
  exact one_div_lt_one_div_of_lt hn0 hpow

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
