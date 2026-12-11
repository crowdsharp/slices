import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Tutte–Jaeger Nowhere-Zero ℤ₂×ℤ₂ 4-Flow Implies 3-Eulerian Cycle Double Cover (`lemma-klein-four-flow-3cycle-double-cover`): Given two mod-2 Eulerian subgraphs φ₁, φ₂ whose union covers every edge, the three Eulerian subgraphs φ₁, φ₂, and φ₁ ⊕ φ₂ contain every edge in {01, 10, 11} in exactly 2 of the 3 sets! -/
def lemma_klein_four_flow_3cycle_double_cover_spec : Prop :=
  ∀ (m : ℕ) (φ₁ φ₂ : Fin m → Bool),
    (∀ e : Fin m, φ₁ e = true ∨ φ₂ e = true) →
    ∃ cover : Fin 3 → Fin m → Bool,
      (∀ e : Fin m,
        cover 0 e = φ₁ e ∧ cover 1 e = φ₂ e ∧ cover 2 e = xor (φ₁ e) (φ₂ e)) ∧
      (∀ e : Fin m, ((Finset.univ.filter (fun r : Fin 3 => cover r e = true)).card) = 2)

private def parityRow (i : Fin 3) (a b : Bool) : Bool :=
  if i=0 then a else if i=1 then b else xor a b
private theorem twice : ∀ a b : Bool, a=true ∨ b=true →
    (Finset.univ.filter (fun i : Fin 3 => parityRow i a b=true)).card=2 := by decide

theorem target_lemma : lemma_klein_four_flow_3cycle_double_cover_spec := by
  intro m a b h
  refine ⟨fun r e => parityRow r (a e) (b e),fun e => ⟨rfl,rfl,rfl⟩,fun e => twice _ _ (h e)⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
