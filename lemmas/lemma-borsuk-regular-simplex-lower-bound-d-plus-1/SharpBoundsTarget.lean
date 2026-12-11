import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_borsuk_regular_simplex_lower_bound_d_plus_1/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Regular d-Simplex Lower Bound on Borsuk's Number (d + 1 Pairwise Equidistant Points Require ≥ d + 1 Smaller-Diameter Pieces) (`lemma-borsuk-regular-simplex-lower-bound-d-plus-1`): Constructs 5 explicit points in ℝ⁴ at exact pairwise squared distance 1 (via isometric embedding of the regular 4-simplex!), proving by pigeonhole that b(4) ≥ 5. -/
def lemma_borsuk_regular_simplex_lower_bound_d_plus_1_spec : Prop :=
  ∃ v : Fin 5 → Fin 4 → ℝ,
    (∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ → (∑ j : Fin 4, ((v i₁ j - v i₂ j) ^ 2)) = 1) ∧
    (∀ (k : ℕ) (part : Fin 5 → Fin k), k ≤ 4 →
      ∃ i₁ i₂ : Fin 5, i₁ ≠ i₂ ∧ part i₁ = part i₂)

theorem target_lemma : lemma_borsuk_regular_simplex_lower_bound_d_plus_1_spec := by
  let a := Real.sqrt (2:ℝ)/2
  let b := a*((1 + Real.sqrt 5)/4)
  have ha : a^2 = 1/2 := by
    dsimp [a]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hb : (a-b)^2 + 3*b^2 = 1 := by
    have hs : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
    calc
      _ = a^2*((Real.sqrt 5)^2+3)/4 := by dsimp [b]; ring
      _ = 1 := by rw [ha,hs]; norm_num
  refine ⟨fun i j => if i.val = 4 then b else if i.val = j.val then a else 0, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact (hij rfl).elim |
      (norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ]
       nlinarith only [ha, hb])
  · intro k part hk
    by_contra! h
    have hi : Function.Injective part := by
      intro i j e
      by_contra hn
      exact h i j hn e
    have hcard := Fintype.card_le_of_injective part hi
    simp only [Fintype.card_fin] at hcard
    omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
