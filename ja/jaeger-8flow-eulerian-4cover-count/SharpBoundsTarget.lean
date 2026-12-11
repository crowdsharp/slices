import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Nowhere-Zero ℤ₂³ 8-Flow Eulerian 4-Cover List Size (K = C Subgraphs Covering Every Edge 4 Times) (`jaeger-8flow-eulerian-4cover-count`):
    Exact Bermond-Jackson-Jaeger 7-subgraph Eulerian 4-cover bound for nowhere-zero Z_2^3 8-flows. -/
def Jaeger8flowEulerian4coverCountBound (C : ℝ) : Prop :=
  7 ≤ C ∧
  ∀ (m : ℕ) (φ₁ φ₂ φ₃ : Fin m → Bool),
    (∀ e : Fin m, φ₁ e = true ∨ φ₂ e = true ∨ φ₃ e = true) →
    ∃ (K : ℕ) (cover : Fin K → Fin m → Bool),
      (K : ℝ) ≤ C ∧
      (∀ e : Fin m, ((Finset.univ.filter (fun r : Fin K => cover r e = true)).card) = 4)

end SharpBounds

namespace SharpBounds
private def linearRow (i : Fin 7) (a b c : Bool) : Bool :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => xor a b
  | 4 => xor a c
  | 5 => xor b c
  | _ => xor a (xor b c)
private theorem four : ∀ a b c : Bool,a=true ∨ b=true ∨ c=true →
    (Finset.univ.filter (fun i : Fin 7 => linearRow i a b c=true)).card=4 := by decide

theorem target_bound : Jaeger8flowEulerian4coverCountBound (7) := by
  refine ⟨le_rfl,?_⟩
  intro m a b c nz
  exact ⟨7,fun i e => linearRow i (a e) (b e) (c e),by simp,fun e => four _ _ _ (nz e)⟩
end SharpBounds

#print axioms SharpBounds.target_bound
