/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-compressed-sensing-rip-recovery`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-compressed-sensing-rip-recovery/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Grand Problem Specification — Donoho–Elad Mutual-Coherence Basis-Pursuit Exact Sparse Recovery & RIP Polarization (`summit-compressed-sensing-rip-recovery`):
    Decomposed into nullspace coherence L₁ dominance ((2s − 1)μ < 1 ⇒ ‖h_S‖₁ < ‖h_{S^c}‖₁) + RIP disjoint-support inner-product polarization.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-compressed-sensing-rip-recovery/`. -/
def target_conjecture : Prop :=
  ∀ (m N s : ℕ) (μ : ℝ) (Φ : Fin m → Fin N → ℝ) (x y : Fin N → ℝ),
    1 ≤ s → 0 ≤ μ → (2 * (s : ℝ) - 1) * μ < 1 →
    (∀ j : Fin N, ∑ r : Fin m, (Φ r j) ^ 2 = 1) →
    (∀ j k : Fin N, j ≠ k → |∑ r : Fin m, Φ r j * Φ r k| ≤ μ) →
    ((Finset.univ.filter (fun j : Fin N => x j ≠ 0)).card ≤ s) →
    (∀ r : Fin m, (∑ j : Fin N, Φ r j * y j) = (∑ j : Fin N, Φ r j * x j)) →
    (∃ j : Fin N, y j ≠ x j) →
    (∑ j : Fin N, |x j|) < (∑ j : Fin N, |y j|)

private theorem coordinate_nullspace_bound {m N : ℕ}
    (μ : ℝ) (Φ : Fin m → Fin N → ℝ) (h : Fin N → ℝ)
    (_hμ : 0 ≤ μ)
    (hn : ∀ j, ∑ r, (Φ r j)^2 = 1)
    (hcoh : ∀ j k, j ≠ k → |∑ r, Φ r j * Φ r k| ≤ μ)
    (hker : ∀ r, ∑ k, Φ r k * h k = 0) (j : Fin N) :
    (1+μ) * |h j| ≤ μ * ∑ k, |h k| := by
  classical
  let G (k : Fin N) := ∑ r, Φ r j * Φ r k
  have hdiag : G j = 1 := by simpa [G, pow_two] using hn j
  have hg : (∑ k, G k * h k) = 0 := by
    calc
      _ = ∑ k, ∑ r, Φ r j * (Φ r k * h k) := by
        simp only [G, Finset.sum_mul, mul_assoc]
      _ = ∑ r, Φ r j * (∑ k, Φ r k * h k) := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ = 0 := by simp [hker]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hdiag, one_mul] at hg
  have ha : |h j| = |∑ k ∈ (Finset.univ : Finset (Fin N)).erase j, G k * h k| := by
    rw [show h j = -(∑ k ∈ (Finset.univ : Finset (Fin N)).erase j, G k * h k) by linarith, abs_neg]
  have hb : |h j| ≤ μ * (∑ k ∈ (Finset.univ : Finset (Fin N)).erase j, |h k|) := by
    rw [ha, Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro k hk
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hcoh j k (Finset.mem_erase.mp hk).1.symm) (abs_nonneg _)
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  linarith

theorem target_theorem : target_conjecture := by
  intro m N s μ Φ x y hs hμ hthreshold hnorm hcoh hsupp hmeas hne
  classical
  let h (j : Fin N) := y j - x j
  let S := Finset.univ.filter (fun j : Fin N => x j ≠ 0)
  let H := ∑ j, |h j|
  have hker (r : Fin m) : ∑ j, Φ r j * h j = 0 := by
    simp [h, mul_sub, Finset.sum_sub_distrib, hmeas r]
  have hH : 0 < H := by
    obtain ⟨j,hj⟩ := hne
    have hpos : 0 < |h j| := abs_pos.mpr (sub_ne_zero.mpr hj)
    exact hpos.trans_le (Finset.single_le_sum (fun k _ => abs_nonneg (h k)) (Finset.mem_univ j))
  have hbound : (1+μ) * (∑ j ∈ S, |h j|) ≤ (S.card : ℝ) * μ * H := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _j ∈ S, μ * H :=
        Finset.sum_le_sum (fun j _ => coordinate_nullspace_bound μ Φ h hμ hnorm hcoh hker j)
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  have hcard : (S.card : ℝ) ≤ s := by exact_mod_cast hsupp
  have hcoeff : 2 * (S.card : ℝ) * μ < 1 + μ := by
    have h₁ := mul_le_mul_of_nonneg_right hcard hμ
    nlinarith
  have hmass : 2 * (∑ j ∈ S, |h j|) < H := by
    apply lt_of_mul_lt_mul_left (a := 1+μ) _ (by positivity)
    calc
      (1+μ) * (2 * ∑ j ∈ S, |h j|) ≤ 2 * ((S.card : ℝ) * μ * H) := by linarith
      _ = (2 * (S.card : ℝ) * μ) * H := by ring
      _ < (1+μ) * H := mul_lt_mul_of_pos_right hcoeff hH
  have hsplit : (∑ j ∈ Finset.univ \ S, |h j|) + (∑ j ∈ S, |h j|) = H :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have hx (j : Fin N) (hj : j ∉ S) : x j = 0 := by
    by_contra hne'
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hne'⟩)
  have hx_out : (∑ j ∈ Finset.univ \ S, |x j|) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hx j (Finset.mem_sdiff.mp hj).2, abs_zero]
  have hy_out : (∑ j ∈ Finset.univ \ S, |y j|) = ∑ j ∈ Finset.univ \ S, |h j| := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [show h j = y j by simp [h, hx j (Finset.mem_sdiff.mp hj).2]]
  have hx_in : (∑ j ∈ S, |x j|) ≤ (∑ j ∈ S, |y j|) + (∑ j ∈ S, |h j|) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    rw [show x j = y j + (-h j) by simp [h]]
    simpa only [abs_neg] using abs_add_le (y j) (-h j)
  rw [← Finset.sum_sdiff (Finset.subset_univ S), hx_out, zero_add,
    ← Finset.sum_sdiff (Finset.subset_univ S) (f := fun j => |y j|), hy_out]
  linarith

#print axioms target_theorem

end SharpBounds
