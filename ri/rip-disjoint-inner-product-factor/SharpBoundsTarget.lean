import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.RipDisjointInnerProductFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : RipDisjointInnerProductFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ri/rip-disjoint-inner-product-factor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Candès–Tao RIP Disjoint-Support Inner-Product Polarization Constant (`rip-disjoint-inner-product-factor`):
    Sharp factor C = 1 in Candès & Tao's RIP disjoint-support inner-product lemma. -/
def RipDisjointInnerProductFactorBound (C : ℝ) : Prop :=
  ∀ (m N : ℕ) (δ : ℝ) (Φ : Fin m → Fin N → ℝ) (u w : Fin N → ℝ),
    0 ≤ δ →
    (∀ j : Fin N, u j = 0 ∨ w j = 0) →
    (∀ z : Fin N → ℝ, (∀ j : Fin N, u j = 0 → w j = 0 → z j = 0) →
      (1 - δ) * (∑ j : Fin N, (z j) ^ 2) ≤ (∑ r : Fin m, (∑ j : Fin N, Φ r j * z j) ^ 2) ∧
      (∑ r : Fin m, (∑ j : Fin N, Φ r j * z j) ^ 2) ≤ (1 + δ) * (∑ j : Fin N, (z j) ^ 2)) →
    |∑ r : Fin m, (∑ j : Fin N, Φ r j * u j) * (∑ k : Fin N, Φ r k * w k)| ≤
      C * δ * Real.sqrt (∑ j : Fin N, (u j) ^ 2) * Real.sqrt (∑ j : Fin N, (w j) ^ 2)

theorem target_bound : RipDisjointInnerProductFactorBound (1) := by
  classical
  intro m N δ Φ u w _ hdisj hrip
  let a := Real.sqrt (∑ j : Fin N, u j ^ 2)
  let b := Real.sqrt (∑ j : Fin N, w j ^ 2)
  let image (z : Fin N → ℝ) (r : Fin m) := ∑ j : Fin N, Φ r j * z j
  let K := ∑ r : Fin m, image u r * image w r
  change |K| ≤ 1 * δ * a * b
  have ha_sq : a ^ 2 = ∑ j : Fin N, u j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hb_sq : b ^ 2 = ∑ j : Fin N, w j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have zero_of_sq_sum (z : Fin N → ℝ) (hz : (∑ j : Fin N, z j ^ 2) = 0) (i : Fin N) : z i = 0 := by
    have hi := Finset.single_le_sum (f := fun j : Fin N => z j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hz] at hi
    by_contra hne
    exact (not_lt_of_ge hi) (sq_pos_of_ne_zero hne)
  by_cases ha0 : a = 0
  · have hu := zero_of_sq_sum u (by rw [← ha_sq, ha0]; norm_num)
    simp [K, image, hu, ha0]
  by_cases hb0 : b = 0
  · have hw := zero_of_sq_sum w (by rw [← hb_sq, hb0]; norm_num)
    simp [K, image, hw, hb0]
  let z (t : ℝ) (j : Fin N) := b * u j + t * a * w j
  have hnorm (t : ℝ) (ht : t ^ 2 = 1) : (∑ j : Fin N, z t j ^ 2) = 2 * a ^ 2 * b ^ 2 := calc
    _ = ∑ j : Fin N, (b ^ 2 * u j ^ 2 + a ^ 2 * w j ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      rcases hdisj j with hu | hw
      · simp only [z, hu, mul_zero, zero_add, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
        calc
          (t * a * w j) ^ 2 = t ^ 2 * (a ^ 2 * w j ^ 2) := by ring
          _ = a ^ 2 * w j ^ 2 := by simp only [ht, one_mul]
      · simp only [z, hw, mul_zero, add_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← ha_sq, ← hb_sq]
      ring
  have hlin (t : ℝ) (r : Fin m) : image (z t) r = b * image u r + t * a * image w r := by
    dsimp only [image, z]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have H (t : ℝ) (ht : t ^ 2 = 1) :
      (1 - δ) * (2 * a ^ 2 * b ^ 2) ≤ (∑ r : Fin m, (b * image u r + t * a * image w r) ^ 2) ∧
      (∑ r : Fin m, (b * image u r + t * a * image w r) ^ 2) ≤ (1 + δ) * (2 * a ^ 2 * b ^ 2) := by
    have hz := hrip (z t) (by intro j hu hw; simp only [z, hu, hw, mul_zero, add_zero])
    change _ ≤ (∑ r : Fin m, image (z t) r ^ 2) ∧ (∑ r : Fin m, image (z t) r ^ 2) ≤ _ at hz
    simpa only [hnorm t ht, hlin t] using hz
  have hplus := H 1 (by norm_num)
  have hminus := H (-1) (by norm_num)
  have hdiff :
      (∑ r : Fin m, (b * image u r + 1 * a * image w r) ^ 2) -
      (∑ r : Fin m, (b * image u r + (-1) * a * image w r) ^ 2) =
      (4 * a * b) * K := by
    rw [← Finset.sum_sub_distrib]
    unfold K
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun r _ => by ring)
  have hpos : 0 < 4 * a * b := by
    have ha : 0 < a := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ha0)
    have hb : 0 < b := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hb0)
    positivity
  have habs : |(4 * a * b) * K| ≤ 4 * δ * a ^ 2 * b ^ 2 := by
    rw [abs_le]
    constructor <;> linarith only [hplus.1, hplus.2, hminus.1, hminus.2, hdiff]
  rw [abs_mul, abs_of_pos hpos] at habs
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  calc
    _ ≤ 4 * δ * a ^ 2 * b ^ 2 := habs
    _ = _ := by ring

end SharpBounds

#print axioms SharpBounds.target_bound
