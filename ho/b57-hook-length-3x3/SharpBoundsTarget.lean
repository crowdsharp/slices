import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for 3×3 Standard Young Tableaux Count `f^{(3,3,3)} = 42 ≥ C`. -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.univ.filter (fun f : Fin 3 → Fin 3 → Fin 9 =>
    Function.Bijective (fun p : Fin 3 × Fin 3 => f p.1 p.2) ∧
    (∀ r : Fin 3, (f r 0).1 < (f r 1).1 ∧ (f r 1).1 < (f r 2).1) ∧
    (∀ c : Fin 3, (f 0 c).1 < (f 1 c).1 ∧ (f 1 c).1 < (f 2 c).1))).card : ℝ)

end SharpBounds

namespace SharpBounds

private def codes : List ℕ :=
  [369792324, 370323756, 370324476, 370848636, 370849356, 374575212, 374581692,
  375106644, 375107364, 375113124, 375113844, 375631524, 375632244, 375644484,
  375645204, 375645852, 376162884, 376163604, 376169364, 376170084, 376170732,
  379299132, 379305612, 379830564, 379831284, 379837044, 379837764, 380355444,
  380356164, 380368404, 380369124, 380369772, 380886804, 380887524, 380893284,
  380894004, 380894652, 381359196, 381359916, 381365676, 381366396, 381367044]

private def code (i : Fin 42) : ℕ := codes.get i

private def tableau (i : Fin 42) (r c : Fin 3) : Fin 9 :=
  ⟨(code i / 9^(3*r.val+c.val))%9,Nat.mod_lt _ (by decide)⟩

private def encode (f : Fin 3 → Fin 3 → Fin 9) : ℕ :=
  (f 0 0).val * 9^0
    + (f 0 1).val * 9^1
    + (f 0 2).val * 9^2
    + (f 1 0).val * 9^3
    + (f 1 1).val * 9^4
    + (f 1 2).val * 9^5
    + (f 2 0).val * 9^6
    + (f 2 1).val * 9^7
    + (f 2 2).val * 9^8

private theorem encode_tableau (i : Fin 42) : encode (tableau i) = code i := by
  fin_cases i <;> rfl

private theorem code_injective : Function.Injective code := by
  have hn : codes.Nodup := by decide +kernel
  exact hn.injective_get

private theorem tableau_valid (i : Fin 42) :
    Function.Bijective (fun p : Fin 3 × Fin 3 => tableau i p.1 p.2) ∧
    (∀ r : Fin 3, (tableau i r 0).1 < (tableau i r 1).1 ∧ (tableau i r 1).1 < (tableau i r 2).1) ∧
    (∀ c : Fin 3, (tableau i 0 c).1 < (tableau i 1 c).1 ∧ (tableau i 1 c).1 < (tableau i 2 c).1) := by
  fin_cases i <;> decide +kernel

private theorem count_from_witnesses {α β : Type} [Fintype α] [Fintype β]
    (P : β → Prop) [DecidablePred P] (f : α → β)
    (hf : ∀ i, P (f i)) (hinj : Function.Injective f) :
    Fintype.card α ≤ (Finset.univ.filter P).card := by
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn f
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf i⟩
  · intro i _ j _ he
    exact hinj he

private theorem tableau_injective : Function.Injective tableau := by
  intro i j he
  apply code_injective
  simpa only [encode_tableau] using congrArg encode he

theorem target_bound : target_pred (42 : ℝ) := by
  unfold target_pred
  change ((42 : ℕ):ℝ) ≤ _
  apply Nat.cast_le.mpr
  exact count_from_witnesses
    (fun f : Fin 3 → Fin 3 → Fin 9 =>
      Function.Bijective (fun p : Fin 3 × Fin 3 => f p.1 p.2) ∧
      (∀ r : Fin 3, (f r 0).1 < (f r 1).1 ∧ (f r 1).1 < (f r 2).1) ∧
      (∀ c : Fin 3, (f 0 c).1 < (f 1 c).1 ∧ (f 1 c).1 < (f 2 c).1))
    tableau tableau_valid tableau_injective

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
