import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.DilworthWidthHeightProductFloorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : DilworthWidthHeightProductFloorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/dilworth-width-height-product-floor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Poset Chain-Cover × Max-Chain Cardinality Product Floor (K · L ≥ C · n) (`dilworth-width-height-product-floor`):
    Exact sharp constant C = 1 in width * height >= C * n for finite chain decompositions. -/
def DilworthWidthHeightProductFloorBound (C : ℝ) : Prop :=
  ∀ (n K L : ℕ) (chain_of : Fin n → Fin K),
    1 ≤ n →
    (∀ r : Fin K, ((Finset.univ.filter (fun u : Fin n => chain_of u = r)).card) ≤ L) →
    C * (n : ℝ) ≤ (K : ℝ) * (L : ℝ)

theorem target_bound : DilworthWidthHeightProductFloorBound (1) := by
  intro n K L chain_of _ hL
  have hnat : n ≤ K * L := calc
    _ = ∑ r : Fin K, (Finset.univ.filter (fun u : Fin n => chain_of u = r)).card := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_eq_sum_card_fiberwise (f := chain_of) (s := Finset.univ)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
    _ ≤ ∑ _r : Fin K, L := Finset.sum_le_sum (fun r _ => hL r)
    _ = K * L := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  simpa only [one_mul] using (show (n : ℝ) ≤ (K : ℝ) * (L : ℝ) by exact_mod_cast hnat)

end SharpBounds

#print axioms SharpBounds.target_bound
