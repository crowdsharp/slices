/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_mahler_cube_crosspolytope_duality/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Cube–Cross-Polytope Exact Polar Duality ([−1, 1]^d)° = B₁^d (`lemma-mahler-cube-crosspolytope-duality`): Proves the exact bipolar duality between the ℓ_∞ unit cube [−1, 1]^d and the ℓ_1 cross-polytope {∑ |y_i| ≤ 1} achieving Mahler's 4^d / d! benchmark. -/
def lemma_mahler_cube_crosspolytope_duality_spec : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    (∀ y : Fin d → ℝ,
      (∀ x : Fin d → ℝ, (∀ i : Fin d, |x i| ≤ 1) → (∑ i : Fin d, x i * y i) ≤ 1) ↔
      (∑ i : Fin d, |y i|) ≤ 1) ∧
    (∀ x : Fin d → ℝ,
      (∀ y : Fin d → ℝ, (∑ i : Fin d, |y i|) ≤ 1 → (∑ i : Fin d, x i * y i) ≤ 1) ↔
      (∀ i : Fin d, |x i| ≤ 1))

private noncomputable def polarSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private theorem polarSign_abs (x : ℝ) : |polarSign x| = 1 := by
  unfold polarSign
  split_ifs <;> norm_num

private theorem polarSign_mul (x : ℝ) : polarSign x*x = |x| := by
  by_cases hx : 0 ≤ x
  · simp [polarSign,hx,abs_of_nonneg hx]
  · simp [polarSign,hx,abs_of_neg (lt_of_not_ge hx)]

private theorem pairing_bound {d : ℕ} (x y : Fin d → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    (∑ i, x i*y i) ≤ ∑ i, |y i| := by
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ |x i * y i| := le_abs_self _
    _ = |x i| * |y i| := abs_mul _ _
    _ ≤ 1 * |y i| := mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)
    _ = _ := one_mul _

theorem target_lemma : lemma_mahler_cube_crosspolytope_duality_spec := by
  intro d hd
  constructor
  · intro y
    constructor
    · intro h
      simpa only [polarSign_mul] using h (fun i => polarSign (y i)) (fun i => (polarSign_abs _).le)
    · intro h x hx
      exact (pairing_bound x y hx).trans h
  · intro x
    constructor
    · intro h i
      let y (j : Fin d) := if j=i then polarSign (x i) else 0
      have hsum : (∑ j, |y j|) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [y,polarSign_abs]
        · intro j _ hj
          simp [y,hj]
        · simp
      have hpair : (∑ j, x j*y j) = |x i| := by
        rw [Finset.sum_eq_single i]
        · simpa [y,mul_comm] using polarSign_mul (x i)
        · intro j _ hj
          simp [y,hj]
        · simp
      have hh := h y hsum.le
      rwa [hpair] at hh
    · intro h y hy
      exact (pairing_bound x y h).trans hy

#print axioms target_lemma

end CrowdSharp.Lemmas
