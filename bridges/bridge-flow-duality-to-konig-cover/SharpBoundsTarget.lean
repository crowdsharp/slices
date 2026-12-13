/- CrowdSharp V8.88.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-flow-duality-to-konig-cover (flow-cut-weak-duality-ratio -> konig-weak-duality-cover-ratio)
   Formula:  C_Konig = u  (1 -> 1)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `flow-cut-weak-duality-ratio` to `konig-weak-duality-cover-ratio`. -/
def target_bound : Prop :=
  ∀ (u : ℝ),
    (∀ (N : ℕ) (s t : Fin N) (cap flow : Fin N → Fin N → ℝ) (S : Finset (Fin N)),
      s ∈ S → t ∉ S →
      (∀ a b : Fin N, 0 ≤ flow a b ∧ flow a b ≤ cap a b) →
      (∀ a : Fin N, a ≠ s → a ≠ t → (∑ b : Fin N, flow a b) = (∑ b : Fin N, flow b a)) →
      ((∑ b : Fin N, flow s b) - (∑ b : Fin N, flow b s)) ≤
        u * (∑ a ∈ S, ∑ b ∈ Finset.univ \ S, cap a b)) →
    (∀ (m n k : ℕ) (E : Fin m → Fin n → Prop) (L : Fin k → Fin m) (R : Fin k → Fin n)
       (CL : Finset (Fin m)) (CR : Finset (Fin n)),
      Function.Injective L → Function.Injective R →
      (∀ r : Fin k, E (L r) (R r)) →
      (∀ a : Fin m, ∀ b : Fin n, E a b → a ∈ CL ∨ b ∈ CR) →
      (k : ℝ) ≤ u * ((CL.card + CR.card : ℕ) : ℝ))

theorem target_bridge : target_bound := by
  intro u hFlow m n k E L R CL CR hL hR hMatch hCover
  classical
  let cap (a b : Fin 2) : ℝ := if a=0 ∧ b=1 then 1 else 0
  have hNZ : ∀ a b, 0 ≤ cap a b ∧ cap a b ≤ cap a b := by
    intro a b
    unfold cap
    split <;> norm_num
  have hflow := hFlow 2 0 1 cap cap {0} (by simp) (by decide) hNZ
    (by intro a ha hb; fin_cases a <;> contradiction)
  have hS : (Finset.univ \ ({0} : Finset (Fin 2))) = {1} := by decide
  rw [hS] at hflow
  have hu : (1 : ℝ) ≤ u := by
    simp only [Finset.sum_singleton,Fin.sum_univ_two] at hflow
    simpa [cap] using hflow
  let f (i : Fin k) : (↥CL) ⊕ (↥CR) :=
    if hi : L i ∈ CL then Sum.inl ⟨L i,hi⟩
    else Sum.inr ⟨R i,(hCover _ _ (hMatch i)).resolve_left hi⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    by_cases ha : L a ∈ CL <;> by_cases hb : L b ∈ CL
    · apply hL
      simpa [f,ha,hb] using hab
    · simp [f,ha,hb] at hab
    · simp [f,ha,hb] at hab
    · apply hR
      simpa [f,ha,hb] using hab
  have hc := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_coe] at hc
  exact (by exact_mod_cast hc : (k : ℝ) ≤ ((CL.card+CR.card : ℕ) : ℝ)).trans
    (by simpa using mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (CL.card+CR.card)))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
