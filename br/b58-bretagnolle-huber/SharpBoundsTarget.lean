import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/br/b58-bretagnolle-huber/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Bretagnolle–Huber Inequality:
    `TV(P, Q) ≤ C · √(1 - exp(-D_KL(P ‖ Q)))` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i, 0 < p i) → (∀ i, 0 < q i) →
    (∑ i : Fin n, p i) = 1 → (∑ i : Fin n, q i) = 1 →
    ((∑ i : Fin n, |p i - q i|) / 2) ≤
      C * Real.sqrt (1 - Real.exp (-(∑ i : Fin n, p i * Real.log (p i / q i))))

theorem target_bound : target_pred (1) := by
  intro n p q hp hq hpsum hqsum
  rw [one_mul]
  let P (i : Fin n) := Real.sqrt (p i)
  let Q (i : Fin n) := Real.sqrt (q i)
  let A := ∑ i, P i*Q i
  let D := ∑ i, p i*Real.log (p i/q i)
  let X (i : Fin n) := -Real.log (p i/q i)/2
  let W := ∑ i, |p i-q i|
  have hP i : (P i)^2=p i := Real.sq_sqrt (hp i).le
  have hQ i : (Q i)^2=q i := Real.sq_sqrt (hq i).le
  have hPn i : 0≤P i := Real.sqrt_nonneg _
  have hQn i : 0≤Q i := Real.sqrt_nonneg _
  have hsum : (∑ i, p i*X i) = -D/2 := by
    calc
      _ = ∑ i, -(p i * Real.log (p i/q i))* (2 : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro i _
        unfold X
        ring
      _ = _ := by
        unfold D
        rw [← Finset.sum_mul,Finset.sum_neg_distrib,div_eq_mul_inv]
  have hterm (i : Fin n) : p i * Real.exp (X i) = P i*Q i := by
    have he : Real.exp (X i)^2 = q i/p i := by
      rw [pow_two,← Real.exp_add,show X i+X i = -Real.log (p i/q i) by unfold X; ring,
        Real.exp_neg,Real.exp_log (div_pos (hp i) (hq i)),inv_div]
    apply (mul_self_inj_of_nonneg (mul_nonneg (hp i).le (Real.exp_pos _).le)
      (mul_nonneg (hPn i) (hQn i))).mp
    rw [← pow_two (p i * Real.exp (X i)),← pow_two (P i*Q i),mul_pow,mul_pow,he,hP,hQ]
    field_simp [(hp i).ne'] <;> ring
  have hJ := convexOn_exp.map_sum_le
    (fun (i : Fin n) _ => (hp i).le) hpsum (fun i _ => Set.mem_univ (X i))
  simp only [smul_eq_mul,hsum,hterm] at hJ
  change Real.exp (-D/2) ≤ A at hJ
  have hA : 0 ≤ A := (Real.exp_pos _).le.trans hJ
  have hExp : Real.exp (-D) ≤ A^2 := by
    have ht := pow_le_pow_left₀ (Real.exp_pos (-D/2)).le hJ 2
    rwa [pow_two (Real.exp (-D/2)),← Real.exp_add,show -D/2+-D/2 = -D by ring] at ht
  have hAbs i : |P i-Q i| *(P i+Q i) = |p i-q i| := by
    rw [← abs_of_nonneg (add_nonneg (hPn i) (hQn i)),← abs_mul]
    apply congrArg abs
    nlinarith only [hP i,hQ i]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n => |P i-Q i|) (fun i : Fin n => P i+Q i)
  have hMinus : (∑ i, |P i-Q i|^2) = 2-2*A := by
    simp_rw [sq_abs,sub_sq,hP,hQ,show ∀ i : Fin n, 2*P i*Q i=2*(P i*Q i) from fun i => mul_assoc _ _ _]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,hpsum,hqsum]
    change (1:ℝ)-2*A+1=_
    ring
  have hPlus : (∑ i, (P i+Q i)^2) = 2+2*A := by
    simp_rw [add_sq,hP,hQ,show ∀ i : Fin n, 2*P i*Q i=2*(P i*Q i) from fun i => mul_assoc _ _ _]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hpsum,hqsum]
    change (1:ℝ)+2*A+1=_
    ring
  simp only [hAbs,hMinus,hPlus] at hCS
  change W^2 ≤ (2-2*A)*(2+2*A) at hCS
  change W/2 ≤ Real.sqrt (1-Real.exp (-D))
  apply Real.le_sqrt_of_sq_le
  nlinarith only [hCS,hExp]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
