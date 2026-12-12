import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pa/b50-paley-zygmund-half/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Paley–Zygmund Lower Tail at `θ = 1/2`:
    for nonnegative `x_i`, `P(X ≥ (1/2) E[X]) · E[X²] ≥ C · (E[X])²` (sharp `C = 1/4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x p : Fin n → ℝ),
    (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ p i) → (∑ i : Fin n, p i) = 1 →
    let μ := ∑ i : Fin n, p i * x i
    C * μ ^ 2 ≤ (∑ i : Fin n, if μ / 2 ≤ x i then p i else 0) * (∑ i : Fin n, p i * (x i) ^ 2)

theorem target_bound : target_pred (1/4) := by
  classical
  intro n x p hx hp hw
  let m := ∑ i : Fin n, p i * x i
  let u : Fin n → ℝ := fun i => if m / 2 ≤ x i then Real.sqrt (p i) else 0
  let v : Fin n → ℝ := fun i => Real.sqrt (p i) * x i
  have hm : 0 ≤ m := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hx i))
  have hab (i : Fin n) : u i * v i = if m / 2 ≤ x i then p i * x i else 0 := by
    dsimp only [u, v]
    split_ifs
    · rw [← mul_assoc, Real.mul_self_sqrt (hp i)]
    · rw [zero_mul]
  have huu (i : Fin n) : (u i)^2 = if m / 2 ≤ x i then p i else 0 := by
    dsimp only [u]
    split_ifs
    · exact Real.sq_sqrt (hp i)
    · simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hvv (i : Fin n) : (v i)^2 = p i * (x i)^2 := by
    dsimp only [v]
    rw [mul_pow, Real.sq_sqrt (hp i)]
  have htail (i : Fin n) : p i * x i ≤ u i * v i + (m / 2) * p i := by
    rw [hab]
    split_ifs with h
    · exact le_add_of_nonneg_right (mul_nonneg (by linarith) (hp i))
    · rw [zero_add, mul_comm (m / 2)]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (hp i)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => htail i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw, mul_one] at hs
  have hhalf : m / 2 ≤ ∑ i : Fin n, u i * v i := by
    change m ≤ (∑ i : Fin n, u i * v i) + m/2 at hs
    linarith
  have hC := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hsq : (1/4 : ℝ) * m^2 ≤ (∑ i : Fin n, u i * v i)^2 := by
    have hm' : 0 ≤ m/2 := by linarith
    have hpos := mul_nonneg (sub_nonneg.mpr hhalf) (add_nonneg (hm'.trans hhalf) hm')
    nlinarith
  simpa only [huu,hvv] using hsq.trans hC

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
