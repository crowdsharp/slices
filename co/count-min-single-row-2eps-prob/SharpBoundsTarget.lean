import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Count-Min Sketch Single-Row (B = 2/ε) Overestimation Probability (`count-min-single-row-2eps-prob`):
    Sharp Markov per-row failure ceiling 1/2 powering Count-Min Sketch d-row amplification. -/
def CountMinSingleRow2epsProbBound (C : ℝ) : Prop :=
  ∀ (S : ℕ) (E : Fin S → ℝ) (M : ℝ),
    1 ≤ S → 0 ≤ M → (∀ s : Fin S, 0 ≤ E s) → (∑ s : Fin S, E s) ≤ (S : ℝ) * M →
    (((Finset.univ.filter (fun s : Fin S => 2 * M < E s)).card : ℝ) / (S : ℝ)) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : CountMinSingleRow2epsProbBound (1/2) := by
  intro S E M hS hM hE hsum
  have half : 2*(Finset.univ.filter (fun i : Fin S => 2*M < E i)).card ≤ S := by
    classical
    let A := Finset.univ.filter (fun i : Fin S => 2*M<E i)
    change 2*A.card ≤ S
    by_cases hA : A.Nonempty
    · have hlt : (∑ i ∈ A, 2*M) < ∑ i ∈ A, E i :=
        Finset.sum_lt_sum_of_nonempty hA (fun i hi => (Finset.mem_filter.mp hi).2)
      have hle : (∑ i ∈ A, E i) ≤ ∑ i : Fin S, E i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hE i)
      simp only [Finset.sum_const,nsmul_eq_mul] at hlt
      by_contra! hbad
      have hc : (S:ℝ) ≤ 2*(A.card:ℝ) := by exact_mod_cast hbad.le
      nlinarith only [hlt,hle,hsum,mul_nonneg (sub_nonneg.mpr hc) hM]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hA]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (show 0<S by omega))).2
  have hR : 2*((Finset.univ.filter (fun i : Fin S => 2*M<E i)).card:ℝ) ≤ S := by exact_mod_cast half
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
