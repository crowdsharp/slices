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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/da/b58-data-processing-chi2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Data Processing Inequality for `χ²`-Divergence (2-state channel):
    `χ²(p K ‖ q K) ≤ C · χ²(p ‖ q)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (K : Fin 2 → Fin 2 → ℝ) (p q : Fin 2 → ℝ),
    (∀ i j, 0 < K i j) → (∀ i, (∑ j : Fin 2, K i j) = 1) →
    (∀ i, 0 < p i) → (∀ i, 0 < q i) →
    (∑ i : Fin 2, p i) = 1 → (∑ i : Fin 2, q i) = 1 →
    let pk := fun j : Fin 2 => ∑ i : Fin 2, p i * K i j
    let qk := fun j : Fin 2 => ∑ i : Fin 2, q i * K i j
    (∑ j : Fin 2, (pk j - qk j) ^ 2 / qk j) ≤ C * ∑ i : Fin 2, (p i - q i) ^ 2 / q i

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro K p q hK hrow hp hq hp1 hq1
  dsimp only
  rw [one_mul]
  calc
    _ ≤ ∑ j : Fin 2, ∑ i : Fin 2, (p i-q i)^2 / q i * K i j := by
      apply Finset.sum_le_sum
      intro j _
      have hh : 0 < ∑ i : Fin 2, q i * K i j :=
        Finset.sum_pos (fun i _ => mul_pos (hq i) (hK i j)) Finset.univ_nonempty
      apply (div_le_iff₀ hh).mpr
      simp only [← Finset.sum_sub_distrib, ← sub_mul]
      have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
        (r := fun i => (p i-q i)*K i j) (f := fun i => q i * K i j)
        (g := fun i => (p i-q i)^2 / q i * K i j) Finset.univ
        (fun i _ => mul_nonneg (hq i).le (hK i j).le)
        (fun i _ => mul_nonneg (div_nonneg (sq_nonneg _) (hq i).le) (hK i j).le)
        (fun i _ => le_of_eq (by field_simp [(hq i).ne'] <;> ring))
      simpa only [mul_comm (∑ i : Fin 2, q i * K i j) _] using h
    _ = ∑ i : Fin 2, ∑ j : Fin 2, (p i-q i)^2 / q i * K i j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum,hrow i,mul_one]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
