/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-perron-frobenius-collatz-wielandt`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-perron-frobenius-collatz-wielandt/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Perron–Frobenius Collatz–Wielandt Min–Max Spectral Sandwich Theorem (`summit-perron-frobenius-collatz-wielandt`):
    For every non-negative matrix A ≥ 0 admitting a strictly positive left Perron eigenvector u > 0 with uᵀ A = ρ uᵀ, every positive test vector x > 0 satisfies min_i (Ax)_i / x_i ≤ ρ ≤ max_i (Ax)_i / x_i.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-perron-frobenius-collatz-wielandt/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℝ) (u x : Fin n → ℝ) (ρ : ℝ),
    1 ≤ n →
    (∀ i j : Fin n, 0 ≤ A i j) →
    (∀ i : Fin n, 0 < u i ∧ 0 < x i) →
    (∀ j : Fin n, (∑ i : Fin n, u i * A i j) = ρ * u j) →
    (∃ i_min : Fin n, ((∑ j : Fin n, A i_min j * x j) / x i_min) ≤ ρ) ∧
    (∃ i_max : Fin n, ρ ≤ ((∑ j : Fin n, A i_max j * x j) / x i_max))


theorem target_theorem : target_conjecture := by
  intro n A u x rho hn _ hpos heig
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let row (i : Fin n) := ∑ j, A i j * x j
  let weight (i : Fin n) := u i * x i
  have hweight (i : Fin n) : 0 < weight i := mul_pos (hpos i).1 (hpos i).2
  have hstep (i : Fin n) : weight i * (row i / x i) = u i * row i := by
    change (u i * x i) * (row i / x i) = u i * row i
    field_simp [(hpos i).2.ne']
  have havg : (∑ i, weight i * (row i / x i)) = ∑ i, weight i * rho := by
    simp only [hstep]
    calc
      (∑ i, u i * row i) = ∑ i, ∑ j, (u i * A i j) * x j := by
        simp only [row, Finset.mul_sum, mul_assoc]
      _ = ∑ j, ∑ i, (u i * A i j) * x j := Finset.sum_comm
      _ = ∑ j, weight j * rho := by
        have hl (j : Fin n) : (∑ i, (u i * A i j) * x j) = (rho * u j) * x j := by
          rw [← Finset.sum_mul, heig]
        simp only [hl]
        exact Finset.sum_congr rfl (fun j _ => by ring)
  constructor
  · by_contra! h
    exact (Finset.sum_lt_sum_of_nonempty hnonempty (fun i _ =>
      mul_lt_mul_of_pos_left (h i) (hweight i))).ne havg.symm
  · by_contra! h
    exact (Finset.sum_lt_sum_of_nonempty hnonempty (fun i _ =>
      mul_lt_mul_of_pos_left (h i) (hweight i))).ne havg

end SharpBounds

#print axioms SharpBounds.target_theorem
