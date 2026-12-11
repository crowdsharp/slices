module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/he/b60-hellinger-tv-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Total variation squared bounded by Hellinger squared: `(p - q)^2 ≤ C * ((√p - √q)^2 + (√(1-p) - √(1-q))^2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
    (p - q) ^ 2 ≤ C * ((Real.sqrt p - Real.sqrt q) ^ 2 + (Real.sqrt (1 - p) - Real.sqrt (1 - q)) ^ 2)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro p q hp hp' hq hq'
  let d₁ := Real.sqrt p - Real.sqrt q
  let d₂ := Real.sqrt (1 - p) - Real.sqrt (1 - q)
  let s₁ := Real.sqrt p + Real.sqrt q
  let s₂ := Real.sqrt (1 - p) + Real.sqrt (1 - q)
  have hp₁ := Real.sq_sqrt hp
  have hq₁ := Real.sq_sqrt hq
  have hp₂ := Real.sq_sqrt (sub_nonneg.mpr hp')
  have hq₂ := Real.sq_sqrt (sub_nonneg.mpr hq')
  have hsum : s₁ ^ 2 + s₂ ^ 2 ≤ 4 := by
    have hd₁ := sq_nonneg d₁
    have hd₂ := sq_nonneg d₂
    dsimp only [d₁, d₂] at hd₁ hd₂
    dsimp only [s₁, s₂]
    nlinarith only [hp₁, hq₁, hp₂, hq₂, hd₁, hd₂]
  have hnorm : d₁ * s₁ - d₂ * s₂ = 2 * (p - q) := by
    dsimp only [d₁, d₂, s₁, s₂]
    nlinarith only [hp₁, hq₁, hp₂, hq₂]
  have hcs : (d₁ * s₁ - d₂ * s₂) ^ 2 ≤ (d₁ ^ 2 + d₂ ^ 2) * (s₁ ^ 2 + s₂ ^ 2) := by
    nlinarith only [sq_nonneg (d₁ * s₂ + d₂ * s₁)]
  rw [hnorm] at hcs
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ d₁ ^ 2 + d₂ ^ 2)
  change (p - q) ^ 2 ≤ 1 * (d₁ ^ 2 + d₂ ^ 2)
  nlinarith only [hcs, hmul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
