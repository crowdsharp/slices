import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-ostrowski-midpoint-grid-m20-lip1/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-ostrowski-midpoint-grid-m20-lip1` — Numerical Analysis · Discrete Ostrowski Bounds):
    Discrete Ostrowski Midpoint Deviation Constant on 41-Point Grid (Lipschitz Step L = 1).
    A. M. Ostrowski's (1938) discrete midpoint quadrature bound L·m(m+1) = 420 across 41 symmetric grid points with |Δf| ≤ 1, strictly tighter than uniform radius bound L·m(2m+1) = 820. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ f : ℕ → ℝ,
    (∀ k ∈ Finset.range 40, |f (k + 1) - f k| ≤ (1 : ℝ)) →
    |(41 : ℝ) * f 20 - (∑ k ∈ Finset.range 41, f k)| ≤ C

private theorem gridDistance {N : ℕ} (f : ℕ → ℝ)
    (h : ∀ k ∈ Finset.range N, |f (k+1) - f k| ≤ 1)
    (k d : ℕ) (hkd : k+d ≤ N) : |f (k+d) - f k| ≤ (d : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hh := h (k+d) (Finset.mem_range.mpr (by omega))
    have hi := ih (by omega)
    calc
      _ = |(f (k+d+1) - f (k+d)) + (f (k+d) - f k)| := by
        rw [Nat.add_succ]
        congr 1
        ring
      _ ≤ |f (k+d+1) - f (k+d)| + |f (k+d) - f k| := abs_add_le _ _
      _ ≤ 1 + (d : ℝ) := add_le_add hh hi
      _ = _ := by rw [Nat.cast_succ, add_comm]

theorem target_bound : target_pred (420) := by
  refine ⟨by norm_num, ?_⟩
  intro f h
  have hpt (k : ℕ) (hk : k ∈ Finset.range 41) :
      |f 20 - f k| ≤ (((20 - k : ℕ) + (k - 20 : ℕ) : ℕ) : ℝ) := by
    have hk' := Finset.mem_range.mp hk
    by_cases hkm : k ≤ 20
    · have he : k + (20 - k) = 20 := by omega
      have hb := gridDistance f h k (20-k) (by omega)
      rw [he] at hb
      simpa only [Nat.sub_eq_zero_of_le hkm, add_zero] using hb
    · have hmk : 20 ≤ k := by omega
      have he : 20 + (k-20) = k := by omega
      have hb := gridDistance f h 20 (k-20) (by omega)
      rw [he, abs_sub_comm] at hb
      simpa only [Nat.sub_eq_zero_of_le hmk, zero_add] using hb
  calc
    _ = |∑ k ∈ Finset.range 41, (f 20 - f k)| := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num only [Nat.cast_ofNat]
    _ ≤ ∑ k ∈ Finset.range 41, |f 20 - f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range 41, (((20 - k : ℕ) + (k - 20 : ℕ) : ℕ) : ℝ) :=
      Finset.sum_le_sum hpt
    _ = _ := by norm_num [Finset.sum_range_succ]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
