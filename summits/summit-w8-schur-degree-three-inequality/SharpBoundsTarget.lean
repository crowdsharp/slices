/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w8-schur-degree-three-inequality`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w8-schur-degree-three-inequality/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Schur's Degree-3 Symmetric Inequality (a(a−b)(a−c) + b(b−c)(b−a) + c(c−a)(c−b) ≥ 0) (`summit-w8-schur-degree-three-inequality`):
    Proved by Issai Schur: for all non-negative reals a, b, c ≥ 0, a(a−b)(a−c) + b(b−c)(b−a) + c(c−a)(c−b) ≥ 0, with equality iff a = b = c or two are equal and the third is 0. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w8-schur-degree-three-inequality/`. -/
def target_conjecture : Prop :=
  ∀ (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
    0 ≤ a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b)

private theorem ordered_schur (a b c : ℝ) (hc : 0≤c) (hcb : c≤b) (hba : b≤a) :
    0 ≤ (a-b)*(a*(a-c)-b*(b-c)) + c*(a-c)*(b-c) := by
  have hca := hcb.trans hba
  have h : a*(a-c)-b*(b-c) = (a-b)*(a+b-c) := by ring
  rw [h]
  have hsum : 0 ≤ a+b-c := by linarith only [hc,hcb,hba]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hba) (mul_nonneg (sub_nonneg.mpr hba) hsum))
    (mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hca)) (sub_nonneg.mpr hcb))

private theorem schur_nonnegative (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0 ≤ a*(a-b)*(a-c) + b*(b-c)*(b-a) + c*(c-a)*(c-b) := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · nlinarith only [ordered_schur c b a ha hab hbc]
    · by_cases hac : a ≤ c
      · nlinarith only [ordered_schur b c a ha hac (le_of_not_ge hbc)]
      · nlinarith only [ordered_schur b a c hc (le_of_not_ge hac) hab]
  · by_cases hac : a ≤ c
    · nlinarith only [ordered_schur c a b hb (le_of_not_ge hab) hac]
    · by_cases hbc : b ≤ c
      · nlinarith only [ordered_schur a c b hb hbc (le_of_not_ge hac)]
      · nlinarith only [ordered_schur a b c hc (le_of_not_ge hbc) (le_of_not_ge hab)]

theorem target_theorem : target_conjecture  := by
  exact schur_nonnegative

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
