/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-schweitzer-reversed-am-hm-inequality-all-n`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-schweitzer-reversed-am-hm-inequality-all-n/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Schweitzer's Reversed Arithmetic–Harmonic Mean Inequality ((∑ a_i)(∑ 1/a_i) ≤ ((m + M)² / (4 m M)) n²) (`summit-schweitzer-reversed-am-hm-inequality-all-n`):
    Pál Schweitzer (1914) proved the exact converse to AM ≥ HM: for any n numbers 0 < m ≤ a₁, …, a_n ≤ M, (∑_{i=1}^n a_i)(∑_{i=1}^n 1/a_i) ≤ ((m + M)² / (4 m M)) n², with exact equality for every even n when n/2 terms equal m and n/2 equal M!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-schweitzer-reversed-am-hm-inequality-all-n/`. -/
def target_conjecture : Prop :=
  ∀ {n : ℕ} (m M : ℝ) (a : Fin n → ℝ),
    0 < m → m ≤ M →
    (∀ i : Fin n, m ≤ a i ∧ a i ≤ M) →
    (∑ i : Fin n, a i) * (∑ i : Fin n, 1 / a i) ≤ ((m + M) ^ 2 / (4 * m * M)) * ((n : ℝ) ^ 2)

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

theorem target_theorem : target_conjecture := by
  exact @reverse_am_hm

end SharpBounds

#print axioms SharpBounds.target_theorem
