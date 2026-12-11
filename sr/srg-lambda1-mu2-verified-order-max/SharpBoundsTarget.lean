import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Maximum Known Realized Vertex Order Among srg(n, k, 1, 2) Graphs Below 99 vs. Berlekamp 243 (n ≥ C) (`srg-lambda1-mu2-verified-order-max`):
    Largest vertex count C for which an explicit srg(n, k, 1, 2) graph is constructed in Lean 4. -/
def SrgLambda1Mu2VerifiedOrderMaxBound (C : ℝ) : Prop :=
  ∃ (n k : ℕ) (adj : Fin n → Fin n → Bool),
    3 ≤ n ∧ n ≤ 300 ∧ C ≤ (n : ℝ) ∧
    (∀ u : Fin n, adj u u = false) ∧
    (∀ u v : Fin n, adj u v = adj v u) ∧
    (∀ u : Fin n, (Finset.univ.filter (fun w => adj u w = true)).card = k) ∧
    (∀ u v : Fin n, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = 1) ∧
    (∀ u v : Fin n, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = 2)

end SharpBounds

namespace SharpBounds
private abbrev V := Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3

private def steps : Finset V := {(1, 0, 0, 0, 0), (1, 0, 2, 2, 1), (1, 2, 2, 0, 0), (2, 0, 1, 0, 2), (1, 1, 2, 2, 1), (0, 0, 2, 2, 0), (2, 1, 0, 2, 2), (2, 0, 2, 0, 0), (2, 1, 0, 1, 0), (2, 1, 0, 1, 1), (0, 2, 0, 0, 1), (2, 0, 0, 0, 0), (2, 0, 1, 1, 2), (2, 1, 1, 0, 0), (1, 0, 2, 0, 1), (2, 2, 1, 1, 2), (0, 0, 1, 1, 0), (1, 2, 0, 1, 1), (1, 0, 1, 0, 0), (1, 2, 0, 2, 0), (1, 2, 0, 2, 2), (0, 1, 0, 0, 2)}

private def common (z : V) := steps.filter (fun t => t-z ∈ steps)

private def profile (z : V) : Prop :=
  (z ∈ steps ↔ -z ∈ steps) ∧ (common z).card = if z = 0 then 22 else if z ∈ steps then 1 else 2

private instance (z : V) : Decidable (profile z) := by unfold profile; infer_instance

private theorem row00 : ∀ c d e : Fin 3, profile (0, 0, c, d, e) := by decide
private theorem row01 : ∀ c d e : Fin 3, profile (0, 1, c, d, e) := by decide
private theorem row02 : ∀ c d e : Fin 3, profile (0, 2, c, d, e) := by decide
private theorem row10 : ∀ c d e : Fin 3, profile (1, 0, c, d, e) := by decide
private theorem row11 : ∀ c d e : Fin 3, profile (1, 1, c, d, e) := by decide
private theorem row12 : ∀ c d e : Fin 3, profile (1, 2, c, d, e) := by decide
private theorem row20 : ∀ c d e : Fin 3, profile (2, 0, c, d, e) := by decide
private theorem row21 : ∀ c d e : Fin 3, profile (2, 1, c, d, e) := by decide
private theorem row22 : ∀ c d e : Fin 3, profile (2, 2, c, d, e) := by decide

private theorem allProfiles (z : V) : profile z := by
  obtain ⟨a,b,c,d,e⟩ := z
  fin_cases a <;> fin_cases b
  · exact row00 c d e
  · exact row01 c d e
  · exact row02 c d e
  · exact row10 c d e
  · exact row11 c d e
  · exact row12 c d e
  · exact row20 c d e
  · exact row21 c d e
  · exact row22 c d e

private noncomputable def coords : Fin 243 ≃ V := Fintype.equivOfCardEq (by simp [V])

private noncomputable def delta (u : Fin 243) : Fin 243 ≃ V where
  toFun w := coords w - coords u
  invFun z := coords.symm (z + coords u)
  left_inv w := by simp
  right_inv z := by simp

private noncomputable def edge (u v : Fin 243) : Bool := decide (coords v - coords u ∈ steps)

private theorem countCommon (u v : Fin 243) :
    (Finset.univ.filter (fun w => edge u w = true ∧ edge v w = true)).card =
    (common (coords v - coords u)).card := by
  apply Finset.card_equiv (delta u)
  intro w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, edge, decide_eq_true_eq, common]
  change (_ ∧ _) ↔ (_ ∧ (coords w - coords u) - (coords v - coords u) ∈ steps)
  rw [show (coords w - coords u) - (coords v - coords u) = coords w - coords v by abel]
  rfl

theorem target_bound : SrgLambda1Mu2VerifiedOrderMaxBound (243) := by
  refine ⟨243, 22, edge, by decide, by decide, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    simp only [edge, sub_self]
    decide
  · intro u v
    have h := (allProfiles (coords v - coords u)).1
    rw [neg_sub] at h
    simp only [edge, h]
  · intro u
    calc
      _ = steps.card := Finset.card_equiv (delta u) (fun w => by simp [edge, delta])
      _ = 22 := by decide
  · intro u v huv h
    have hne : coords v - coords u ≠ 0 := sub_ne_zero.mpr (fun e => huv (coords.injective e).symm)
    have hm : coords v - coords u ∈ steps := of_decide_eq_true h
    rw [countCommon, (allProfiles _).2, if_neg hne, if_pos hm]
  · intro u v huv h
    have hne : coords v - coords u ≠ 0 := sub_ne_zero.mpr (fun e => huv (coords.injective e).symm)
    have hm : coords v - coords u ∉ steps := of_decide_eq_false h
    rw [countCommon, (allProfiles _).2, if_neg hne, if_neg hm]

end SharpBounds

#print axioms SharpBounds.target_bound
