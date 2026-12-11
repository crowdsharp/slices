/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.KonigWeakDualityCoverRatioBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : KonigWeakDualityCoverRatioBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ko/konig-weak-duality-cover-ratio/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Kőnig–Egerváry Matching-to-Vertex-Cover Weak Duality Ratio (|M| ≤ C · (|C_L| + |C_R|)) (`konig-weak-duality-cover-ratio`):
    Exact sharp constant C = 1 in Kőnig's bipartite matching–cover weak duality. -/
def KonigWeakDualityCoverRatioBound (C : ℝ) : Prop :=
  ∀ (m n k : ℕ) (E : Fin m → Fin n → Prop) (L : Fin k → Fin m) (R : Fin k → Fin n)
    (CL : Finset (Fin m)) (CR : Finset (Fin n)),
    Function.Injective L → Function.Injective R →
    (∀ t : Fin k, E (L t) (R t)) →
    (∀ u : Fin m, ∀ v : Fin n, E u v → u ∈ CL ∨ v ∈ CR) →
    (k : ℝ) ≤ C * ((CL.card + CR.card : ℕ) : ℝ)

private theorem coverCard {m n k : ℕ} (E : Fin m → Fin n → Prop) (L : Fin k → Fin m)
    (R : Fin k → Fin n) (CL : Finset (Fin m)) (CR : Finset (Fin n))
    (hL : Function.Injective L) (hR : Function.Injective R)
    (he : ∀ t, E (L t) (R t)) (hc : ∀ u v, E u v → u ∈ CL ∨ v ∈ CR) :
    k ≤ CL.card + CR.card := by
  let A := (Finset.univ : Finset (Fin k)).filter (fun t => L t ∈ CL)
  let B := (Finset.univ : Finset (Fin k)).filter (fun t => L t ∉ CL)
  have hA : A.card ≤ CL.card := by
    apply Finset.card_le_card_of_injOn L _ hL.injOn
    intro t ht
    exact (Finset.mem_filter.mp ht).2
  have hB : B.card ≤ CR.card := by
    apply Finset.card_le_card_of_injOn R _ hR.injOn
    intro t ht
    exact (hc (L t) (R t) (he t)).resolve_left (Finset.mem_filter.mp ht).2
  have hcard : A.card + B.card = k := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  omega

theorem target_bound : KonigWeakDualityCoverRatioBound 1 := by
  intro m n k E L R CL CR hL hR he hc
  simp only [one_mul]
  exact_mod_cast coverCard E L R CL CR hL hR he hc

theorem coefficient_floor (C : ℝ) (h : KonigWeakDualityCoverRatioBound C) : 1 ≤ C := by
  have hh := h 1 1 1 (fun _ _ => True) id id Finset.univ (∅ : Finset (Fin 1))
    Function.injective_id Function.injective_id (fun _ => trivial) (fun u _ _ => Or.inl (Finset.mem_univ u))
  norm_num at hh
  exact hh

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
