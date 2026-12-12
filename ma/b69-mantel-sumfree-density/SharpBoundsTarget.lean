import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

namespace SharpBounds

/-- Sum-free subset of `{1, ..., 2n}` of density `1/2`: odd numbers have `|A| / (2n) ≥ C` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 * n) ∧
      (∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) ∧
      C ≤ (A.card : ℝ) / ((2 * n : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1/2) := by
  intro n hn
  let A := (Finset.range n).image (fun i => 2*i+1)
  have hc : A.card = n := by
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : ℕ => 2*i+1) from by
      intro i j h
      change 2*i+1 = 2*j+1 at h
      omega),Finset.card_range]
  refine ⟨A,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hin := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro x hx y hy hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k,_,he⟩ := Finset.mem_image.mp hz
    omega
  · rw [hc]
    apply (le_div_iff₀ (by exact_mod_cast (show 0<2*n by omega))).2
    push_cast
    linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
