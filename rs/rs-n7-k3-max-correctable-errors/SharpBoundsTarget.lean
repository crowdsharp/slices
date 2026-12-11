import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Length-7 Dimension-3 Reed–Solomon Code Exact Unique Error-Correction Capacity (e_max = C = 2) (`rs-n7-k3-max-correctable-errors`):
    Exact maximum unique-decoding error radius C = 2 of a [7, 3, 5] Reed-Solomon code. -/
def RsN7K3MaxCorrectableErrorsBound (C : ℝ) : Prop :=
  C ≤ 2 ∧
  ∀ (x y : Fin 7 → ℝ) (P₁ P₂ : Polynomial ℝ),
    Function.Injective x →
    (P₁ = 0 ∨ P₁.natDegree < 3) → (P₂ = 0 ∨ P₂.natDegree < 3) →
    ((Finset.univ.filter (fun i : Fin 7 => y i ≠ P₁.eval (x i))).card : ℝ) ≤ C →
    ((Finset.univ.filter (fun i : Fin 7 => y i ≠ P₂.eval (x i))).card : ℝ) ≤ C →
    P₁ = P₂

end SharpBounds

namespace SharpBounds
private theorem agreement {n k : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    {P Q : Polynomial ℝ} (hk : 1 ≤ k) (hp : P = 0 ∨ P.natDegree < k)
    (hq : Q = 0 ∨ Q.natDegree < k)
    (hc : (Finset.univ.filter fun i => P.eval (x i) ≠ Q.eval (x i)).card + k ≤ n) : P = Q := by
  classical
  let S := Finset.univ.filter fun i => P.eval (x i) = Q.eval (x i)
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq P Q (f := fun i : S => x i.val)
    (hx.comp Subtype.val_injective)
  · intro i
    exact (Finset.mem_filter.mp i.prop).2
  · rw [Fintype.card_coe]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => P.eval (x i) = Q.eval (x i))
    change S.card + (Finset.univ.filter fun i => P.eval (x i) ≠ Q.eval (x i)).card = _ at hsum
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have hdeg (T : Polynomial ℝ) (ht : T = 0 ∨ T.natDegree < k) : T.natDegree < k := by
      rcases ht with rfl | ht
      · rw [Polynomial.natDegree_zero]
        omega
      · exact ht
    exact (max_lt (hdeg P hp) (hdeg Q hq)).trans_le (by omega)

theorem target_bound : RsN7K3MaxCorrectableErrorsBound (2) := by
  classical
  refine ⟨le_rfl, ?_⟩
  intro x y P Q hx hp hq ha hb
  let A := Finset.univ.filter fun i => y i ≠ P.eval (x i)
  let B := Finset.univ.filter fun i => y i ≠ Q.eval (x i)
  have hA : A.card ≤ 2 := by exact_mod_cast ha
  have hB : B.card ≤ 2 := by exact_mod_cast hb
  apply agreement hx (by decide : 1 ≤ 3) hp hq
  have hsub : (Finset.univ.filter fun i => P.eval (x i) ≠ Q.eval (x i)) ⊆ A ∪ B := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    by_cases h' : y i = P.eval (x i)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h'' => h (h'.symm.trans h'')⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
  omega
end SharpBounds

#print axioms SharpBounds.target_bound
