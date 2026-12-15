import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Pi.Bounds

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Gautschi's Gamma Ratio at `s = 1/2`:
    for all `n ≥ 1`, `Real.Gamma (n + 1) / Real.Gamma (n + 1/2) ≤ √(n + C)` (sharp `C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + (1 : ℝ) / 2) ≤ Real.sqrt ((n : ℝ) + C)

private theorem half_baseline : target_pred (1 / 2) := by
  unfold target_pred
  refine ⟨by norm_num,?_⟩
  intro n hn

  have HW (x s : ℝ) (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      Real.Gamma (x+s) ≤ x^s * Real.Gamma x := by
    rcases eq_or_lt_of_le hs0 with rfl | hs
    · simp only [add_zero,Real.rpow_zero,one_mul,le_refl]
    rcases eq_or_lt_of_le hs1 with he | ht
    · subst s
      rw [Real.Gamma_add_one hx.ne',Real.rpow_one]
    have H := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
      (s := x) (t := x+1) (a := 1-s) (b := s) hx (by positivity) (by linarith only [ht]) hs (by ring)
    rw [show (1-s)*x + s*(x+1) = x+s by ring, Real.Gamma_add_one hx.ne',
      Real.mul_rpow hx.le (Real.Gamma_pos_of_pos hx).le] at H
    calc
      _ ≤ _ := H
      _ = x^s * (Real.Gamma x^(1-s)*Real.Gamma x^s) := by ring
      _ = _ := by rw [← Real.rpow_add (Real.Gamma_pos_of_pos hx), show 1-s+s = 1 by ring, Real.rpow_one]

  have hpos : (0:ℝ) < (n:ℝ)+1/2 := by positivity
  apply (div_le_iff₀ (Real.Gamma_pos_of_pos hpos)).mpr
  rw [Real.sqrt_eq_rpow]
  have h := HW ((n:ℝ)+1/2) (1/2) hpos (by norm_num) (by norm_num)
  rw [show (n:ℝ)+1/2+1/2 = (n:ℝ)+1 by ring] at h
  exact h


private noncomputable abbrev shift : ℝ := 273239545 / 1000000000

private noncomputable def ratio (n : ℕ) : ℝ :=
  Real.Gamma ((n:ℝ)+1) / Real.Gamma ((n:ℝ)+(1:ℝ)/2)

private theorem ratio_nonneg (n : ℕ) : 0 ≤ ratio n := by
  unfold ratio
  exact div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
    (Real.Gamma_pos_of_pos (by positivity)).le

private theorem ratio_succ (n : ℕ) :
    ratio (n+1) = ((n:ℝ)+1)/((n:ℝ)+1/2) * ratio n := by
  simp only [ratio, Nat.cast_succ]
  rw [show (n:ℝ)+1+1/2 = ((n:ℝ)+1/2)+1 by ring,
    Real.Gamma_add_one (by positivity : (0:ℝ) < (n:ℝ)+1/2).ne',
    Real.Gamma_add_one (by positivity : (0:ℝ) < (n:ℝ)+1).ne']
  rw [div_mul_div_comm]

private noncomputable def normalized (n : ℕ) : ℝ := (ratio n)^2 / ((n:ℝ)+shift)

private theorem normalized_succ (n : ℕ) (hn : 2 ≤ n) :
    normalized n ≤ normalized (n+1) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hstep : ((n:ℝ)+1/2)^2*((n:ℝ)+1+shift) ≤ ((n:ℝ)+1)^2*((n:ℝ)+shift) := by
    dsimp [shift]
    nlinarith only [hn']
  unfold normalized
  rw [ratio_succ, Nat.cast_succ, mul_pow, div_pow, div_mul_eq_mul_div, div_div]
  apply (div_le_div_iff₀ (by unfold shift; positivity) (by unfold shift; positivity)).mpr
  have h := mul_le_mul_of_nonneg_right hstep (sq_nonneg (ratio n))
  nlinarith only [h]

private theorem normalized_monotone {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) :
    normalized n ≤ normalized m := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact ih.trans (normalized_succ k (hn.trans hk))

private theorem normalized_le (n : ℕ) (hn : 2 ≤ n) : normalized n ≤ 1 := by
  by_contra! hb
  let δ : ℝ := normalized n - 1
  have hδ : 0 < δ := sub_pos.mpr hb
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(2*δ) + (n:ℝ))
  have hmn : n ≤ m := by
    exact_mod_cast (show (n:ℝ) ≤ m from by
      have h0 : 0 ≤ 1/(2*δ) := by positivity
      linarith only [hm,h0])
  have hmono := normalized_monotone hn hmn
  have hr : ratio m ≤ Real.sqrt ((m:ℝ)+1/2) := half_baseline.2 m (by omega)
  have hsq := pow_le_pow_left₀ (ratio_nonneg m) hr 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  have hquot : normalized m ≤ ((m:ℝ)+1/2)/((m:ℝ)+shift) :=
    div_le_div_of_nonneg_right hsq (by unfold shift; positivity)
  have hmul := (le_div_iff₀ (show 0 < (m:ℝ)+shift by unfold shift; positivity)).mp
    (hmono.trans hquot)
  have hgrow : (1/2:ℝ) < δ*(m:ℝ) := by
    have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have hl : 1/(2*δ) < (m:ℝ) := by linarith only [hm, hn0]
    have hh := (div_lt_iff₀ (by positivity : 0 < 2*δ)).mp hl
    nlinarith only [hh]
  have hterm := mul_nonneg (show 0 ≤ shift by norm_num [shift]) (sub_nonneg.mpr hb.le)
  dsimp [δ] at hgrow
  nlinarith only [hmul,hgrow,hterm,show 0 ≤ shift by norm_num [shift]]

private theorem ratio_one : ratio 1 = 2/Real.sqrt Real.pi := by
  unfold ratio
  rw [Nat.cast_one, show (1:ℝ)+1=2 by norm_num, Real.Gamma_two,
    add_comm (1:ℝ) (1/2:ℝ), Real.Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0),
    Real.Gamma_one_half_eq]
  field_simp

theorem target_bound : target_pred (273239545 / 1000000000) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn
  change ratio n ≤ Real.sqrt ((n:ℝ)+shift)
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by unfold shift; positivity)]
  by_cases h1 : n = 1
  · subst n
    rw [ratio_one, div_pow, Real.sq_sqrt Real.pi_pos.le]
    norm_num only [Nat.cast_one, show (2:ℝ)^2 = 4 by norm_num]
    apply (div_le_iff₀ Real.pi_pos).mpr
    try dsimp [shift]
    linarith only [Real.pi_gt_d20]
  · have h := (div_le_iff₀ (show 0 < (n:ℝ)+shift by unfold shift; positivity)).mp
      (normalized_le n (by omega))
    simpa only [one_mul] using h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
