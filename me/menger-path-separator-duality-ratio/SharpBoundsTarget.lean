import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Menger Path-Packing to Vertex-Separator Weak-Duality Ratio (|P| ≤ C · |S|, C = 1) (`menger-path-separator-duality-ratio`):
    Exact Menger weak-duality ratio C = 1 bounding internally disjoint path count by separator size. -/
def MengerPathSeparatorDualityRatioBound (C : ℝ) : Prop :=
  ∀ (n k : ℕ) (I : Fin k → Finset (Fin n)) (S : Finset (Fin n)),
    1 ≤ k →
    (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Disjoint (I r₁) (I r₂)) →
    (∀ r : Fin k, ((I r) ∩ S).Nonempty) →
    (k : ℝ) ≤ C * (S.card : ℝ)

end SharpBounds

namespace SharpBounds
private theorem hit_card : ∀ (n k : ℕ) (I : Fin k → Finset (Fin n)) (S : Finset (Fin n)),
    (∀ a b, a≠b → Disjoint (I a) (I b)) → (∀ r, ((I r)∩S).Nonempty) → k≤S.card := by
  intro n k I S hd hit
  classical
  choose f hf using hit
  have loc (r) := Finset.mem_inter.mp (hf r)
  have inj : Function.Injective f := by
    intro a b he
    by_contra ne
    exact Finset.disjoint_left.mp (hd a b ne) (loc a).1 (he ▸ (loc b).1)
  have h := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=S) f (fun r _ => (loc r).2) (fun _ _ _ _ e => inj e)
  simpa using h
theorem target_bound : MengerPathSeparatorDualityRatioBound (1) := by
  intro n k I S _ hd hh
  rw [one_mul]
  exact_mod_cast hit_card n k I S hd hh
end SharpBounds

#print axioms SharpBounds.target_bound
