/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sc/schweitzer-octave-range-reversal-constant/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Schweitzer AM–HM Reversal Constant on Octave Dynamic Range [1, 2] ((1 + 2)² / 8 = 9/8) (`schweitzer-octave-range-reversal-constant`):
    Sharp upper ratio 9/8 between arithmetic mean and harmonic mean on [1, 2]. -/
def target_prop (C : ℝ) : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ),
    (∀ i, 1 ≤ a i ∧ a i ≤ 2) →
    (∑ i : Fin n, a i) * (∑ i : Fin n, 1 / a i) ≤ C * ((n : ℝ) ^ 2)

private theorem hyperbola_secant (m M a : ℝ) (hm : 0<m) (hma : m≤a) (haM : a≤M) :
    a+(m*M)/a ≤ m+M := by
  have ha := hm.trans_le hma
  apply le_of_mul_le_mul_right _ ha
  have he : (a+(m*M)/a)*a = a^2+m*M := by field_simp [ha.ne'] <;> ring
  rw [he]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hma) (sub_nonneg.mpr haM)]

private theorem reverse_am_hm_close (m M S T n : ℝ)
    (hm : 0≤m) (hM : 0≤M) (hS : 0≤S) (hT : 0≤T)
    (h : S+m*M*T ≤ n*(m+M)) :
    4*m*M*S*T ≤ (m+M)^2*n^2 := by
  have hpos : 0 ≤ S+m*M*T := by positivity
  have hs := pow_le_pow_left₀ hpos h 2
  nlinarith only [sq_nonneg (S-m*M*T), hs]

private theorem reverse_am_hm {n : ℕ} (m M : ℝ) (a : Fin n → ℝ)
    (hm : 0<m) (hmM : m≤M) (ha : ∀ i, m≤a i ∧ a i≤M) :
    (∑ i, a i)*(∑ i, 1/a i) ≤ ((m+M)^2/(4*m*M))*((n:ℝ)^2) := by
  have hM := hm.trans_le hmM
  have hsum : (∑ i, a i) + m*M*(∑ i, 1/a i) ≤ (n:ℝ)*(m+M) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      hyperbola_secant m M (a i) hm (ha i).1 (ha i).2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    simpa only [div_eq_mul_inv, one_mul] using h
  have h := reverse_am_hm_close m M (∑ i, a i) (∑ i, 1/a i) (n:ℝ) hm.le hM.le
    (Finset.sum_nonneg fun i _ => (hm.trans_le (ha i).1).le)
    (Finset.sum_nonneg fun i _ => div_nonneg zero_le_one (hm.trans_le (ha i).1).le) hsum
  have hd : 0 < 4*m*M := by positivity
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hd).2 (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h)

theorem target_bound : target_prop (9/8) := by
  intro n _ a ha
  have h := reverse_am_hm 1 2 a (by norm_num) (by norm_num) ha
  norm_num at h
  simpa only [one_div] using h

end SharpBounds

#print axioms SharpBounds.target_bound
