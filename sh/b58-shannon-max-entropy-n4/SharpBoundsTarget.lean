import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/- @donor: rational-scaled-log-enclosure | Two-sided rational bounds for logarithms via the atanh series and powers of two. -/
section CrowdSharpDonor
namespace CrowdSharpRationalLog

/-- The first `terms` terms of the atanh expansion of the logarithm. -/
def lower (q : ℚ) (terms : ℕ) : ℚ :=
  2 * ∑ i ∈ Finset.range terms, ((q - 1) / (q + 1)) ^ (2 * i + 1) / (2 * i + 1 : ℕ)

/-- The lower sum plus a geometric majorant of the remaining terms. -/
def upper (q : ℚ) (terms : ℕ) : ℚ :=
  lower q terms + 2 * ((q - 1) / (q + 1)) ^ (2 * terms + 1) /
    (1 - ((q - 1) / (q + 1)) ^ 2)

private theorem transform {q : ℚ} (hq : 1 ≤ q) :
    let z : ℝ := ((q : ℝ) - 1) / ((q : ℝ) + 1)
    0 ≤ z ∧ z < 1 ∧ (1 + z) / (1 - z) = (q : ℝ) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  refine ⟨div_nonneg (by linarith) hden.le, (div_lt_one hden).2 (by linarith), ?_⟩
  field_simp
  ring

theorem lower_le_log {q : ℚ} (hq : 1 ≤ q) (terms : ℕ) :
    (lower q terms : ℝ) ≤ Real.log (q : ℝ) := by
  obtain ⟨hz₀, hz₁, ratio⟩ := transform hq
  have h := Real.sum_range_le_log_div hz₀ hz₁ terms
  rw [ratio] at h
  unfold lower
  push_cast
  linarith only [h]

theorem log_le_upper {q : ℚ} (hq : 1 ≤ q) (terms : ℕ) :
    Real.log (q : ℝ) ≤ (upper q terms : ℝ) := by
  obtain ⟨hz₀, hz₁, ratio⟩ := transform hq
  have h := Real.log_div_le_sum_range_add hz₀ hz₁ terms
  rw [ratio] at h
  unfold upper lower
  push_cast
  rw [mul_div_assoc]
  linarith only [h]

theorem scaled_bounds (k terms : ℕ) {q lo hi : ℚ} (hq : 1 ≤ q)
    (hlo : lo ≤ k * lower 2 terms + lower q terms)
    (hhi : k * upper 2 terms + upper q terms ≤ hi) :
    (lo : ℝ) ≤ Real.log ((2 : ℝ) ^ k * q) ∧ Real.log ((2 : ℝ) ^ k * q) ≤ hi := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) hq)
  rw [Real.log_mul (by positivity) hq₀.ne', Real.log_pow]
  have hlo' := (Rat.cast_le (K := ℝ)).2 hlo
  have hhi' := (Rat.cast_le (K := ℝ)).2 hhi
  push_cast at hlo' hhi'
  have h₂ : (1 : ℚ) ≤ 2 := by norm_num
  exact ⟨hlo'.trans (add_le_add
      (mul_le_mul_of_nonneg_left (lower_le_log h₂ terms) (Nat.cast_nonneg k))
      (lower_le_log hq terms)),
    (add_le_add (mul_le_mul_of_nonneg_left (log_le_upper h₂ terms) (Nat.cast_nonneg k))
      (log_le_upper hq terms)).trans hhi'⟩

example : (0.69314718055994 : ℝ) ≤ Real.log 2 := by
  have h : (69314718055994 / 10^14 : ℚ) ≤ lower 2 18 := by decide +kernel
  have h' := ((Rat.cast_le (K := ℝ)).2 h).trans
    (lower_le_log (by norm_num : (1 : ℚ) ≤ 2) 18)
  norm_num at h' ⊢
  exact h'

end CrowdSharpRationalLog
end CrowdSharpDonor
/- @end_donor -/


private theorem log_two_lower : (0.693147180559945309417232 : ℝ) ≤ Real.log 2 := by
  have h : (43321698784996581838577 / 62500000000000000000000 : ℚ) ≤ CrowdSharpRationalLog.lower 2 31 := by decide +kernel
  have h' := ((Rat.cast_le (K := ℝ)).2 h).trans
    (CrowdSharpRationalLog.lower_le_log (by norm_num : (1 : ℚ) ≤ 2) 31)
  norm_num at h' ⊢
  exact h'

private theorem log_two_upper : Real.log 2 ≤ (0.693147180559945309417233 : ℝ) := by
  have h : CrowdSharpRationalLog.upper 2 31 ≤ (693147180559945309417233 / 1000000000000000000000000 : ℚ) := by decide +kernel
  have h' := (CrowdSharpRationalLog.log_le_upper (by norm_num : (1 : ℚ) ≤ 2) 31).trans
    ((Rat.cast_le (K := ℝ)).2 h)
  norm_num at h' ⊢
  exact h'

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sh/b58-shannon-max-entropy-n4/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Maximum Shannon Entropy on `Fin 4` (in nats):
    for any positive distribution `p` on `Fin 4`, `-∑ p_i log p_i ≤ C` (exact `log 4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : Fin 4 → ℝ, (∀ i, 0 < p i) → (∑ i : Fin 4, p i) = 1 →
    -(∑ i : Fin 4, p i * Real.log (p i)) ≤ C

theorem target_bound : target_pred (1.386294361119890618834466) := by
  intro p hp hsum
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := p) (p := fun i => (p i)⁻¹)
    (fun i _ => (hp i).le) hsum (fun i _ => inv_pos.mpr (hp i))
  simp only [smul_eq_mul, Real.log_inv, mul_neg, Finset.sum_neg_distrib] at h

  have hsum' : (∑ i : Fin 4, p i * (p i)⁻¹) = (4 : ℝ) := by
    simp only [mul_inv_cancel₀ (hp _).ne', Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.log_pow]
    norm_num
  rw [hsum', h4] at h
  linarith only [h,log_two_upper]

example : target_pred ((693147180559945309417233 : ℝ) / 500000000000000000000000) := by
  convert target_bound using 1 <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
