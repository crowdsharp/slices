import MaureyCaratheodoryDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MaureyCaratheodoryDag.ProductEmpiricalMeanVarianceWitness

noncomputable section

private def average {m : ℕ} (w : Fin m → ℝ) (k : ℕ) (F : (Fin k → Fin m) → ℝ) : ℝ :=
  ∑ i : Fin k → Fin m, (∏ t : Fin k, w (i t)) * F i

private theorem average_succ {m k : ℕ} (w : Fin m → ℝ) (F : (Fin (k + 1) → Fin m) → ℝ) :
    average w (k + 1) F = ∑ a : Fin m, w a * average w k (fun i => F (Fin.cons a i)) := by
  unfold average
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Fin m))]
  rw [Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp only [Finset.mul_sum, mul_assoc]

private theorem average_add {m k : ℕ} (w : Fin m → ℝ) (f g : (Fin k → Fin m) → ℝ) :
    average w k (fun i => f i + g i) = average w k f + average w k g := by
  simp only [average, mul_add, Finset.sum_add_distrib]

private theorem average_scale {m k : ℕ} (w : Fin m → ℝ) (a : ℝ) (f : (Fin k → Fin m) → ℝ) :
    average w k (fun i => a * f i) = a * average w k f := by
  rw [average, average, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem mass {m : ℕ} (w : Fin m → ℝ) (hw : ∑ j, w j = 1) (k : ℕ) :
    average w k (fun _ => 1) = 1 := by
  induction k with
  | zero => simp [average]
  | succ k ih => simp [average_succ, ih, hw]

private theorem average_const {m k : ℕ} (w : Fin m → ℝ) (hw : ∑ j, w j = 1) (a : ℝ) :
    average w k (fun _ => a) = a := by
  simpa only [mul_one, mass w hw k] using average_scale (k := k) w a (fun _ => 1)

private theorem firstMoment {m : ℕ} (w f : Fin m → ℝ) (hw : ∑ j, w j = 1)
    (hf : ∑ j, w j * f j = 0) (k : ℕ) :
    average w k (fun i => ∑ t, f (i t)) = 0 := by
  induction k with
  | zero => simp [average]
  | succ k ih =>
    rw [average_succ]
    simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, average_add, average_const w hw, ih, add_zero]
    exact hf

private theorem secondMoment {m : ℕ} (w f : Fin m → ℝ) (hw : ∑ j, w j = 1)
    (hf : ∑ j, w j * f j = 0) (k : ℕ) :
    average w k (fun i => (∑ t, f (i t)) ^ 2) = (k : ℝ) * (∑ j, w j * (f j) ^ 2) := by
  induction k with
  | zero => simp [average]
  | succ k ih =>
    rw [average_succ]
    simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hexpand (a : Fin m) (i : Fin k → Fin m) :
        (f a + ∑ t, f (i t)) ^ 2 =
          (f a) ^ 2 + (2 * f a) * (∑ t, f (i t)) + (∑ t, f (i t)) ^ 2 := by ring
    simp_rw [hexpand, average_add, average_const w hw, average_scale,
      firstMoment w f hw hf k, mul_zero, add_zero, ih]
    rw [Nat.cast_succ, add_mul, one_mul]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, add_comm]

private theorem centeredVariance {m d : ℕ} (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ)
    (hw : ∑ j, w j = 1) (hwpos : ∀ j, 0 ≤ w j) (R : ℝ)
    (hv : ∀ j, (∑ c, (v j c) ^ 2) ≤ R ^ 2) :
    (∑ c : Fin d, ∑ j : Fin m, w j * (v j c - ∑ a, w a * v a c) ^ 2) ≤ R ^ 2 := by
  let μ (c : Fin d) := ∑ a, w a * v a c
  have hC (c : Fin d) :
      (∑ j, w j * (v j c - μ c) ^ 2) = (∑ j, w j * (v j c) ^ 2) - (μ c) ^ 2 := by
    calc
      _ = ∑ j, (w j * (v j c) ^ 2 - (2 * μ c) * (w j * v j c) + (μ c) ^ 2 * w j) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum _ (fun j => w j * v j c),
          ← Finset.mul_sum _ w, hw]
        change _ - (2 * μ c) * μ c + (μ c) ^ 2 * 1 = _
        ring
  change (∑ c, ∑ j, w j * (v j c - μ c) ^ 2) ≤ _
  simp_rw [hC, Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ c, ∑ j, w j * (v j c) ^ 2 := sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ∑ j, w j * (∑ c, (v j c) ^ 2) := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ ≤ ∑ j, w j * R ^ 2 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (hwpos j)
    _ = _ := by rw [← Finset.sum_mul, hw, one_mul]

theorem product_empirical_var_ok : Specs.ProductEmpiricalMeanVarianceWitnessSpec := by
  intro m d k R v w _ _ hk _ hv hwpos hw
  let μ (c : Fin d) := ∑ a, w a * v a c
  let z (c : Fin d) (j : Fin m) := v j c - μ c
  have hz (c : Fin d) : ∑ j, w j * z c j = 0 := by
    simp only [z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul _ w, hw, one_mul, μ, sub_self]
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcenter (i : Fin k → Fin m) (c : Fin d) :
      ((1 / (k : ℝ)) * (∑ t, v (i t) c) - μ c) ^ 2 =
        (1 / (k : ℝ)) ^ 2 * (∑ t, z c (i t)) ^ 2 := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hVar := centeredVariance w v hw hwpos R hv
  change average w k (fun i => ∑ c, ((1 / (k : ℝ)) * (∑ t, v (i t) c) - μ c) ^ 2) ≤ _
  simp_rw [hcenter]
  calc
    _ = ∑ c, average w k (fun i => (1 / (k : ℝ)) ^ 2 * (∑ t, z c (i t)) ^ 2) := by
      unfold average
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ c, (1 / (k : ℝ)) ^ 2 * ((k : ℝ) * (∑ j, w j * (z c j) ^ 2)) := by
      simp_rw [average_scale, secondMoment w _ hw (hz _) k]
    _ = (∑ c, ∑ j, w j * (z c j) ^ 2) / (k : ℝ) := by
      rw [show (∑ c, (1 / (k : ℝ)) ^ 2 * ((k : ℝ) * (∑ j, w j * (z c j) ^ 2))) =
          (1 / (k : ℝ)) ^ 2 * ((k : ℝ) * (∑ c, ∑ j, w j * (z c j) ^ 2)) by
        simp only [Finset.mul_sum]]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hVar hk'.le

end

end MaureyCaratheodoryDag.ProductEmpiricalMeanVarianceWitness

#print axioms MaureyCaratheodoryDag.ProductEmpiricalMeanVarianceWitness.product_empirical_var_ok
