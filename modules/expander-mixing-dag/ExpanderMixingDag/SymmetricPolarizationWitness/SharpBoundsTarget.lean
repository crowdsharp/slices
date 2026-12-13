import ExpanderMixingDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace ExpanderMixingDag.SymmetricPolarizationWitness


theorem symmetric_polarization_ok : ExpanderMixingDag.Specs.SymmetricPolarizationWitnessSpec := by
  classical
  intro n lam adj hlam hsym hquad x y hx hy
  let W (i j : Fin n) : ℝ := if adj i j = true then 1 else 0
  let B (v w : Fin n → ℝ) := ∑ i : Fin n, ∑ j : Fin n, W i j * v i * w j
  let Q (v : Fin n → ℝ) := ∑ i : Fin n, (v i) ^ 2
  have hB (v w : Fin n → ℝ) :
      B v w = ∑ i : Fin n, ∑ j : Fin n,
        (if adj i j = true then v i * w j else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : adj i j = true <;> simp [W, h]
  have hsymB (v w : Fin n → ℝ) : B v w = B w v := by
    change (∑ i : Fin n, ∑ j : Fin n, W i j * v i * w j) =
      ∑ i : Fin n, ∑ j : Fin n, W i j * w i * v j
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hw : W j i = W i j := by simp only [W, hsym j i]
    rw [hw]
    ring
  have polarized (v w : Fin n → ℝ) (hv : ∑ i : Fin n, v i = 0)
      (hw : ∑ i : Fin n, w i = 0) : |B v w| ≤ lam * (Q v + Q w) / 2 := by
    let p := fun i => v i + w i
    let m := fun i => v i - w i
    have hp := hquad p (by simp [p, Finset.sum_add_distrib, hv, hw])
    have hm := hquad m (by simp [m, Finset.sum_sub_distrib, hv, hw])
    rw [← hB p p] at hp
    rw [← hB m m] at hm
    have hpol : B p p - B m m = 4 * B v w := by
      calc
        _ = (∑ i : Fin n, ∑ j : Fin n,
              (2 * (W i j * v i * w j) + 2 * (W i j * w i * v j))) := by
          dsimp only [B, p, m]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 2 * B v w + 2 * B w v := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, B]
        _ = _ := by rw [hsymB w v]; ring
    have hpar : Q p + Q m = 2 * (Q v + Q w) := by
      dsimp only [Q, p, m]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hd : |4 * B v w| ≤ lam * (2 * (Q v + Q w)) := by
      rw [← hpol]
      calc
        _ ≤ |B p p| + |B m m| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (B p p) (-B m m)
        _ ≤ lam * Q p + lam * Q m := add_le_add hp hm
        _ = _ := by rw [← mul_add, hpar]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hd
    linarith only [hd, show lam * (2 * (Q v + Q w)) = 4 * (lam * (Q v + Q w) / 2) by ring]
  have hzero (v : Fin n → ℝ) (hv : Q v = 0) : ∀ i, v i = 0 := by
    intro i
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp hv
      i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp h
  rw [← hB x y]
  by_cases hx₀ : Q x = 0
  · have h := hzero x hx₀
    simp [B, h]
  by_cases hy₀ : Q y = 0
  · have h := hzero y hy₀
    simp [B, h]
  have hxpos : 0 < Q x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (x i)) (Ne.symm hx₀)
  have hypos : 0 < Q y := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (y i)) (Ne.symm hy₀)
  let s := Real.sqrt (Q y)
  let r := Real.sqrt (Q x)
  let v := fun i => s * x i
  let w := fun i => r * y i
  have hsr : 0 < s * r := mul_pos (Real.sqrt_pos.mpr hypos) (Real.sqrt_pos.mpr hxpos)
  have hs : s ^ 2 = Q y := Real.sq_sqrt hypos.le
  have hr : r ^ 2 = Q x := Real.sq_sqrt hxpos.le
  have hsq : (s * r) ^ 2 = Q x * Q y := by rw [mul_pow, hs, hr, mul_comm]
  have hQv : Q v = Q x * Q y := by
    simp only [Q, v, mul_pow, ← Finset.mul_sum, hs]
    ring
  have hQw : Q w = Q x * Q y := by simp only [Q, w, mul_pow, ← Finset.mul_sum, hr]
  have hscale : B v w = (s * r) * B x y := by
    dsimp only [B, v, w]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hv : (∑ i : Fin n, v i) = 0 := by simp [v, ← Finset.mul_sum, hx]
  have hw : (∑ i : Fin n, w i) = 0 := by simp [w, ← Finset.mul_sum, hy]
  have hp := polarized v w hv hw
  rw [hscale, abs_mul, abs_of_pos hsr, hQv, hQw, ← hsq] at hp
  have hle : |B x y| ≤ lam * (s * r) := by
    apply (mul_le_mul_iff_right₀ hsr).mp
    calc
      (s * r) * |B x y| ≤ lam * ((s * r) ^ 2 + (s * r) ^ 2) / 2 := hp
      _ = (s * r) * (lam * (s * r)) := by ring
  have hsqle := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [sq_abs, mul_pow, hsq] at hsqle
  change B x y ^ 2 ≤ lam ^ 2 * Q x * Q y
  simpa only [mul_assoc] using hsqle

end ExpanderMixingDag.SymmetricPolarizationWitness
