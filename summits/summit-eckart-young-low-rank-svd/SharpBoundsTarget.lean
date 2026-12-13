/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-eckart-young-low-rank-svd`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-eckart-young-low-rank-svd/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Eckart–Young–Mirsky Optimal Low-Rank Matrix Approximation Theorem (Frobenius Norm) (`summit-eckart-young-low-rank-svd`):
    For any diagonal singular-value matrix Σ = diag(σ₁ ≥ σ₂ ≥ ··· ≥ σ_n ≥ 0), truncating after the top k singular values achieves minimum Frobenius error ∑_{i>k} σ_i² over all matrices B of column-space dimension ≤ k.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-eckart-young-low-rank-svd/`. -/
def target_conjecture : Prop :=
  ∀ (n k : ℕ) (σ : Fin n → ℝ) (U V : Fin n → Fin k → ℝ),
    k ≤ n →
    (∀ i : Fin n, 0 ≤ σ i) →
    (∀ i j : Fin n, i ≤ j → σ j ≤ σ i) →
    (∀ r s : Fin k, (∑ i : Fin n, U i r * U i s) = (if r = s then 1 else 0)) →
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (σ i) ^ 2) ≤
      ∑ i : Fin n, ∑ j : Fin n, ((if i = j then σ i else 0) - ∑ r : Fin k, U i r * V j r) ^ 2

theorem target_theorem : target_conjecture := by
  intro n k σ U V hkn hσ hsort hU
  obtain he | hkn' := hkn.eq_or_lt
  · subst n
    have hne (i : Fin k) : ¬ k ≤ i.val := Nat.not_le_of_lt i.isLt
    simp [hne, Finset.sum_nonneg, sq_nonneg]
  let combo (z : Fin k → ℝ) (i : Fin n) : ℝ := ∑ r, U i r * z r
  have hinner (z : Fin k → ℝ) (r : Fin k) :
      (∑ i, U i r * combo z i) = z r := by
    simp_rw [combo, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hU, ite_mul, one_mul, zero_mul]
    simp
  have hnorm (z : Fin k → ℝ) : (∑ i, (combo z i)^2) = ∑ r, (z r)^2 := by
    calc
      (∑ i, (combo z i)^2) = ∑ i, ∑ r, (U i r * z r) * combo z i := by
        simp_rw [pow_two, ← Finset.sum_mul]
        rfl
      _ = ∑ r, z r * (∑ i, U i r * combo z i) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ r, (z r)^2 := by simp_rw [hinner, pow_two]
  have herror (j : Fin n) (t : ℝ) (z : Fin k → ℝ) :
      (∑ i, ((if i = j then t else 0) - combo z i)^2) =
        t^2 - 2*t*combo z j + ∑ r, (z r)^2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hnorm]
    simp [apply_ite (fun x : ℝ => x^2), mul_ite, ite_mul]
  let lev (j : Fin n) : ℝ := ∑ r, (U j r)^2
  have hlev0 (j : Fin n) : 0 ≤ lev j := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hlev1 (j : Fin n) : lev j ≤ 1 := by
    have h := herror j 1 (U j)
    have hpos : 0 ≤ ∑ i, ((if i = j then (1 : ℝ) else 0) - combo (U j) i)^2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hnormj : combo (U j) j = lev j := by simp [combo, lev, pow_two]
    rw [hnormj, ← show lev j = ∑ r, (U j r)^2 from rfl] at h
    linarith
  have htrace : (∑ j, lev j) = (k : ℝ) := by
    simp_rw [lev, pow_two]
    rw [Finset.sum_comm]
    simp [hU]
  have hcol (j : Fin n) : σ j ^ 2 * (1 - lev j) ≤
      ∑ i, ((if i = j then σ i else 0) - combo (V j) i)^2 := by
    have hdiag (i : Fin n) : (if i = j then σ i else 0) = (if i = j then σ j else 0) := by
      split <;> simp_all
    simp_rw [hdiag]
    rw [herror]
    have hpos : 0 ≤ ∑ r, (V j r - σ j * U j r)^2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hcross : (∑ r, 2 * V j r * (σ j * U j r)) = 2 * σ j * combo (V j) j := by
      rw [show combo (V j) j = ∑ r, U j r * V j r from rfl, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun r _ => by ring)
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcross, mul_pow,
      ← Finset.mul_sum, ← show lev j = ∑ r, (U j r)^2 from rfl] at hpos
    linarith
  let t : Fin n := ⟨k, hkn'⟩
  let head (i : Fin n) : ℝ := if i < t then 1 else 0
  have hhead : (∑ i, head i) = (k : ℝ) := by
    simp only [head, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilter : Finset.univ.filter (fun i : Fin n => i < t) = Finset.Iio t := by
      ext i
      simp
    rw [hfilter, Fin.card_Iio]
  have hsum : (∑ i, σ i ^ 2 * lev i) ≤ ∑ i, σ i ^ 2 * head i := by
    have hpoint (i : Fin n) : (σ i ^ 2 - σ t ^ 2) * (lev i - head i) ≤ 0 := by
      by_cases hi : i < t
      · have hs : σ t ^ 2 ≤ σ i ^ 2 := by nlinarith [hsort i t hi.le, hσ i, hσ t]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs)
          (by simpa [head, hi] using sub_nonpos.mpr (hlev1 i))
      · have hs : σ i ^ 2 ≤ σ t ^ 2 := by nlinarith [hsort t i (le_of_not_gt hi), hσ i, hσ t]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
          (by simpa [head, hi] using hlev0 i)
    have h := Finset.sum_nonpos (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hpoint i)
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, htrace, hhead] at h
    linarith
  have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (σ i)^2) =
      (∑ i, (σ i)^2) - ∑ i, σ i ^ 2 * head i := by
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by
      by_cases hi : i < t
      · have : ¬ k ≤ i.val := Nat.not_le_of_lt hi
        simp [head, hi, this]
      · have : k ≤ i.val := le_of_not_gt hi
        simp [head, hi, this])
  calc
    _ ≤ ∑ i, σ i^2 * (1 - lev i) := by
      rw [htail]
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      linarith
    _ ≤ ∑ j, ∑ i, ((if i = j then σ i else 0) - combo (V j) i)^2 :=
      Finset.sum_le_sum (fun j _ => hcol j)
    _ = _ := Finset.sum_comm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
