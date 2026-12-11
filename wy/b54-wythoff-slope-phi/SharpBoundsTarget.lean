import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wy/b54-wythoff-slope-phi/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Wythoff's Asymptotic Cold-Position Ratio `⌊n φ²⌋ / ⌊n φ⌋ → φ`:
    for all `n ≥ 1`, `C ≤ (⌊n φ²⌋ + 1) / ⌊n φ⌋` (exact `C = φ`). -/
def target_pred (C : ℝ) : Prop :=
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  ∀ n : ℕ, 1 ≤ n → C * (Nat.floor ((n : ℝ) * φ) : ℝ) ≤ (Nat.floor ((n : ℝ) * φ ^ 2) : ℝ) + 1

theorem target_bound : target_pred (1.618033) := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hlow : (2.236066 : ℝ) < Real.sqrt 5 := by nlinarith only [hs, Real.sqrt_nonneg 5]
  have hhigh : Real.sqrt 5 < 2.238 := by nlinarith only [hs, Real.sqrt_nonneg 5]
  have hφ : 0 < φ := by dsimp only [φ]; linarith
  have hq : φ^2 = φ+1 := by dsimp only [φ]; nlinarith only [hs]
  intro n hn
  change (1.618033 : ℝ) * (Nat.floor ((n : ℝ)*φ) : ℝ) ≤ (Nat.floor ((n : ℝ)*φ^2) : ℝ) + 1
  have hφ' : (1.618033 : ℝ) ≤ φ := by dsimp only [φ]; linarith
  calc
    _ ≤ φ * ((n : ℝ)*φ) := mul_le_mul hφ' (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) hφ.le
    _ = (n : ℝ)*φ^2 := by ring
    _ ≤ _ := (Nat.lt_floor_add_one _).le

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
