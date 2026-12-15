import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1D Quadratic Moreau Decomposition Identity (prox_{λ·½(·)²}(v) = v/(1+λ) + λ·(v/(1+λ)) = v and Moreau Envelope Equals v²/(2(1+λ))!)
CrowdSharp Stage 0 structural lemma `lemma-opt-moreau-proximal-decomposition-pythagoras` feeding `summit-duality-proximal-foundations`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-moreau-proximal-decomposition-pythagoras`. -/
def lemma_statement : Prop :=
  ∀ v lam : ℝ, 0 < lam → (v / (1 + lam)) + (lam * v / (1 + lam)) = v ∧ ((v / (1 + lam)) ^ 2 / 2 + (v - v / (1 + lam)) ^ 2 / (2 * lam) = v ^ 2 / (2 * (1 + lam)))

theorem target_lemma : lemma_statement := by
  intro v lam h
  have hd : 0 < 1 + lam := by linarith
  constructor <;> field_simp [h.ne', hd.ne'] <;> ring

end SharpBounds

#print axioms SharpBounds.target_lemma
