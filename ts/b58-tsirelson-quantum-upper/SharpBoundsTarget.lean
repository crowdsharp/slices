import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Tsirelson's Quantum CHSH Bound (1980):
    for any unit vectors `u0, u1, v0, v1 ∈ ℝ^d`,
    `|⟨u0, v0⟩ + ⟨u0, v1⟩ + ⟨u1, v0⟩ - ⟨u1, v1⟩| ≤ C` (exact `C = 2 √2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (d : ℕ) (u0 u1 v0 v1 : Fin d → ℝ),
    (∑ k : Fin d, (u0 k) ^ 2) = 1 → (∑ k : Fin d, (u1 k) ^ 2) = 1 →
    (∑ k : Fin d, (v0 k) ^ 2) = 1 → (∑ k : Fin d, (v1 k) ^ 2) = 1 →
    |(∑ k : Fin d, u0 k * v0 k) + (∑ k : Fin d, u0 k * v1 k) +
     (∑ k : Fin d, u1 k * v0 k) - (∑ k : Fin d, u1 k * v1 k)| ≤ C

end SharpBounds

namespace SharpBounds

private theorem pairedNorm {d : ℕ} (v0 v1 : Fin d → ℝ)
    (h0 : (∑ k, (v0 k)^2) = 1) (h1 : (∑ k, (v1 k)^2) = 1) :
    (∑ k, (v0 k+v1 k)^2) + (∑ k, (v0 k-v1 k)^2) = 4 := by

  calc
    _ = ∑ k : Fin d, ((v0 k + v1 k)^2 + (v0 k - v1 k)^2) :=
      Finset.sum_add_distrib.symm
    _ = ∑ k : Fin d, (2*(v0 k)^2 + 2*(v1 k)^2) := by
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h0,h1]; norm_num


theorem target_bound : target_pred (282842712474619009761/100000000000000000000) := by
  intro d u0 u1 v0 v1 hu0 hu1 hv0 hv1
  let U (i : Fin d × Fin 2) := if i.2 = 0 then u0 i.1 else u1 i.1
  let V (i : Fin d × Fin 2) := if i.2 = 0 then v0 i.1+v1 i.1 else v0 i.1-v1 i.1
  have hV := pairedNorm v0 v1 hv0 hv1
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin 2)) U V
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_two,U,V,Finset.sum_add_distrib,
       Finset.sum_sub_distrib,mul_add,mul_sub,hu0,hu1] at h
  rw [← mul_add,hV] at h
  norm_num at h
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  convert h.trans (by norm_num : (8:ℝ) ≤ (282842712474619009761/100000000000000000000)^2) using 1
  ring

end SharpBounds

#print axioms SharpBounds.target_bound
