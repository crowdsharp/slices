import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fe/b33-fermat-catalan-hyperbolic-excess-min/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimum Positive Hyperbolic Defect 1 − (1/p + 1/q + 1/r) ≥ C Over Hyperbolic Exponent Triples (`min {1 - (1/p + 1/q + 1/r) > 0 : p, q, r >= 2} = C = 1/42  (attained at {2, 3, 7})`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (p q r : ℕ), 2 ≤ p → 2 ≤ q → 2 ≤ r → (1 : ℝ) / p + (1 : ℝ) / q + (1 : ℝ) / r < 1 → C ≤ 1 - ((1 : ℝ) / p + (1 : ℝ) / q + (1 : ℝ) / r)

private theorem invOrder {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : (1:ℝ)/b ≤ 1/a :=
  one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)
private theorem sortedDefect (p q r : ℕ) (hp : 2 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : (1:ℝ)/p + 1/q + 1/r < 1) : (1:ℝ)/42 ≤ 1 - (1/p + 1/q + 1/r) := by
  by_cases hp' : 4 ≤ p
  · have h₁ := invOrder (by decide : 0 < 4) hp'
    have h₂ := invOrder (by decide : 0 < 4) (hp'.trans hpq)
    have h₃ := invOrder (by decide : 0 < 4) (hp'.trans (hpq.trans hqr))
    norm_num at *
    linarith only [h₁,h₂,h₃]
  by_cases hp3 : p = 3
  · subst p
    by_cases hq : 4 ≤ q
    · have h₂ := invOrder (by decide : 0 < 4) hq
      have h₃ := invOrder (by decide : 0 < 4) (hq.trans hqr)
      norm_num at *
      linarith only [h₂,h₃]
    · have hq3 : q = 3 := by omega
      subst q
      have hr : 4 ≤ r := by
        by_contra! hr
        have he : r = 3 := by omega
        subst r
        norm_num at h
      have h₃ := invOrder (by decide : 0 < 4) hr
      norm_num at *
      linarith only [h₃]
  have hp2 : p = 2 := by omega
  subst p
  by_cases hq2 : q = 2
  · subst q
    have hr : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hpos := one_div_pos.2 hr
    norm_num at h
    linarith only [h,hpos]
  by_cases hq3 : q = 3
  · subst q
    have hr : 7 ≤ r := by
      by_contra! hr
      have hh := invOrder (show 0 < r by omega) (show r ≤ 6 by omega)
      norm_num at h hh
      linarith only [h,hh]
    have hh := invOrder (by decide : 0 < 7) hr
    norm_num at *
    linarith only [hh]
  by_cases hq4 : q = 4
  · subst q
    have hr : 5 ≤ r := by
      by_contra! hr
      have he : r = 4 := by omega
      subst r
      norm_num at h
    have hh := invOrder (by decide : 0 < 5) hr
    norm_num at *
    linarith only [hh]
  have hq : 5 ≤ q := by omega
  have h₂ := invOrder (by decide : 0 < 5) hq
  have h₃ := invOrder (by decide : 0 < 5) (hq.trans hqr)
  norm_num at *
  linarith only [h₂,h₃]

theorem target_bound : target_pred (1/42) := by
  intro p q r hp hq hr h
  by_cases hpq : p ≤ q
  · by_cases hqr : q ≤ r
    · exact sortedDefect p q r hp hpq hqr h
    · by_cases hpr : p ≤ r
      · have H := sortedDefect p r q hp hpr (by omega) (by linarith only [h])
        linarith only [H]
      · have H := sortedDefect r p q hr (by omega) hpq (by linarith only [h])
        linarith only [H]
  · by_cases hpr : p ≤ r
    · have H := sortedDefect q p r hq (by omega) hpr (by linarith only [h])
      linarith only [H]
    · by_cases hqr : q ≤ r
      · have H := sortedDefect q r p hq hqr (by omega) (by linarith only [h])
        linarith only [H]
      · have H := sortedDefect r q p hr (by omega) (by omega) (by linarith only [h])
        linarith only [H]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
