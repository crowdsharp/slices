module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ka/b50-kantorovich-ratio-4/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Kantorovich's Inequality on `[1, 4]`:
    `(∑ p_i x_i) · (∑ p_i / x_i) ≤ C` (sharp `(1 + 4)² / (4 · 4)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x p : Fin n → ℝ),
    (∀ i, 0 ≤ p i) → (∑ i : Fin n, p i) = 1 →
    (∀ i, (1 : ℝ) ≤ x i ∧ x i ≤ (4 : ℝ)) →
    (∑ i : Fin n, p i * x i) * (∑ i : Fin n, p i / x i) ≤ C

theorem target_bound : target_pred (25 / 16) := by
  unfold target_pred
  intro n x p hp hm hx
  let X := ∑ i : Fin n, p i*x i
  let Y := ∑ i : Fin n, p i/x i
  have hpos (i) : 0 < x i := lt_of_lt_of_le zero_lt_one (hx i).1
  have hn : 0 ≤ X+4*Y := add_nonneg
    (Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hpos i).le))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => div_nonneg (hp i) (hpos i).le)))
  have ht (i) : p i*x i + 4*(p i/x i) ≤ (4+1)*p i := by
    apply le_of_mul_le_mul_right _ (hpos i)
    have h0 : (p i*x i + 4*(p i/x i))*x i = p i*((x i)^2+4) := by
      field_simp [(hpos i).ne'] <;> ring
    rw [h0]
    nlinarith only [mul_nonneg (hp i) (mul_nonneg (sub_nonneg.mpr (hx i).1) (sub_nonneg.mpr (hx i).2))]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hm,mul_one] at h
  change X+4*Y ≤ 4+1 at h
  have hs := pow_le_pow_left₀ hn h 2
  change X*Y ≤ _
  nlinarith only [hs,sq_nonneg (X-4*Y)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
