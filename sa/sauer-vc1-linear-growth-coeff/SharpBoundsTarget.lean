import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — VC-Dimension 1 Shattering-Free Maximum Family Growth Coefficient (|F| ≤ C·n + 1) (`sauer-vc1-linear-growth-coeff`):
    Exact sharp slope C = 1 in |F| <= C * n + 1 for families shattering no 2-point set. -/
def SauerVc1LinearGrowthCoeffBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    1 ≤ n →
    (¬ ∃ S : Finset (Fin n), S.card = 2 ∧ ∀ T : Finset (Fin n), T ⊆ S → ∃ A ∈ F, A ∩ S = T) →
    (F.card : ℝ) ≤ C * (n : ℝ) + 1

end SharpBounds

namespace SharpBounds
theorem target_bound : SauerVc1LinearGrowthCoeffBound (1) := by
  intro n F _ hn
  classical
  have hv : F.vcDim ≤ 1 := by
    apply Finset.sup_le
    intro S hS
    by_contra! h
    obtain ⟨T,hT,ht⟩ := Finset.exists_subset_card_eq (show 2≤S.card by omega)
    have hsh := (Finset.mem_shatterer.mp hS).mono_right hT
    apply hn
    refine ⟨T,ht,?_⟩
    intro U hU
    obtain ⟨A,ha,he⟩ := hsh hU
    exact ⟨A,ha,(Finset.inter_comm A T).trans he⟩
  have lim := F.card_le_card_shatterer.trans F.card_shatterer_le_sum_vcDim
  have he : (Finset.Iic F.vcDim) ⊆ Finset.range 2 := fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_Iic.mp hk).trans hv; omega)
  have hb := lim.trans (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun k => (Fintype.card (Fin n)).choose k) he (fun _ _ _ => Nat.zero_le _))
  simp [Finset.sum_range_succ] at hb
  rw [one_mul]
  exact_mod_cast (show F.card ≤ n+1 by omega)
end SharpBounds

#print axioms SharpBounds.target_bound
