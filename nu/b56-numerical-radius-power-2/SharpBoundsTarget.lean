import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fin.VecNotation

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under nu/b56-numerical-radius-power-2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Berger's Numerical Radius Power Inequality (`2×2` Symmetric):
    for 2×2 symmetric `A`, if `|x^T A x| ≤ w` for all unit `x`, then `|x^T A² x| ≤ C · w²` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (w : ℝ),
    A 0 1 = A 1 0 → 0 ≤ w →
    (∀ x : Fin 2 → ℝ, (∑ i, (x i) ^ 2) = 1 → |∑ i, ∑ j, x i * A i j * x j| ≤ w) →
    ∀ x : Fin 2 → ℝ, (∑ i, (x i) ^ 2) = 1 → |∑ i, ∑ j, x i * (A * A) i j * x j| ≤ C * w ^ 2

private def quad (a b d s t : ℝ) : ℝ := a*s^2 + 2*b*s*t + d*t^2

private theorem quad_bound {a b d w : ℝ}
    (h : ∀ s t : ℝ, s^2 + t^2 = 1 → |quad a b d s t| ≤ w)
    (s t : ℝ) : |quad a b d s t| ≤ w * (s^2 + t^2) := by
  by_cases h0 : s^2 + t^2 = 0
  · have hs : s = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith only [h0, sq_nonneg t]) (sq_nonneg s))
    have ht : t = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith only [h0, sq_nonneg s]) (sq_nonneg t))
    simp [hs, ht, quad]
  let r := Real.sqrt (s^2 + t^2)
  have hr2 : r^2 = s^2 + t^2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hr : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h0))
  have hu : (s/r)^2 + (t/r)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero _ hr.ne')]
  have hq := h (s/r) (t/r) hu
  have he : quad a b d (s/r) (t/r) = quad a b d s t / r^2 := by
    unfold quad
    field_simp [hr.ne']
  rw [he, abs_div, abs_of_nonneg (sq_nonneg r)] at hq
  have hb := (div_le_iff₀ (pow_pos hr _)).mp hq
  rwa [hr2] at hb

private theorem bilinear_unit_bound {a b d w s t u v : ℝ}
    (h : ∀ x y : ℝ, x^2 + y^2 = 1 → |quad a b d x y| ≤ w)
    (hs : s^2+t^2=1) (hu : u^2+v^2=1) :
    (a*s+b*t)*u + (b*s+d*t)*v ≤ w := by
  have h₁ := (abs_le.mp (quad_bound h (s+u) (t+v))).2
  have h₂ := (abs_le.mp (quad_bound h (s-u) (t-v))).1
  have he : (s+u)^2+(t+v)^2 + ((s-u)^2+(t-v)^2) = 4 := by
    nlinarith only [hs,hu]
  have hw := congrArg (w * ·) he
  unfold quad at h₁ h₂
  nlinarith only [h₁, h₂, hw]

private theorem squared_action_bound {a b d w s t : ℝ}
    (h : ∀ x y : ℝ, x^2 + y^2 = 1 → |quad a b d x y| ≤ w)
    (hs : s^2+t^2=1) :
    (a*s+b*t)^2+(b*s+d*t)^2 ≤ w^2 := by
  let p := a*s+b*t
  let q := b*s+d*t
  change p^2+q^2 ≤ w^2
  by_cases h0 : p^2+q^2 = 0
  · rw [h0]
    exact sq_nonneg w
  let r := Real.sqrt (p^2+q^2)
  have hr2 : r^2 = p^2+q^2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hr : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm h0))
  have hu : (p/r)^2 + (q/r)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hr2, div_self (pow_ne_zero _ hr.ne')]
  have hb := bilinear_unit_bound h hs hu
  change p*(p/r) + q*(q/r) ≤ w at hb
  have he : p*(p/r) + q*(q/r) = r := by
    calc
      _ = (p^2 + q^2) / r := by ring
      _ = _ := (div_eq_iff hr.ne').2 (by rw [← pow_two, hr2])
  rw [he] at hb
  rw [← hr2]
  exact pow_le_pow_left₀ hr.le hb 2

theorem target_bound : target_pred (1) := by
  intro A w hsym _ hunit x hx
  have h : ∀ s t : ℝ, s^2 + t^2 = 1 →
      |quad (A 0 0) (A 0 1) (A 1 1) s t| ≤ w := by
    intro s t hst
    have hu := hunit (![s,t]) (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hst)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← hsym] at hu
    convert hu using 1
    unfold quad
    ring
  have hx' : (x 0)^2 + (x 1)^2 = 1 := by simpa only [Fin.sum_univ_two] using hx
  have hb := squared_action_bound h hx'
  rw [one_mul]
  have he :
      (∑ i : Fin 2, ∑ j : Fin 2, x i * (A * A) i j * x j) =
       (A 0 0 * x 0 + A 0 1 * x 1)^2 + (A 0 1 * x 0 + A 1 1 * x 1)^2 := by
    simp only [Fin.sum_univ_two, Matrix.mul_apply, ← hsym]
    ring
  rw [he, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact hb

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
