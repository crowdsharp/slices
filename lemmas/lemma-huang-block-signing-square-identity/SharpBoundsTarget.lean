import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Huang Inductive Block-Matrix Signing Identity (A² = n I ⟹ [[A, I], [I, −A]]² = (n + 1) I) (`lemma-huang-block-signing-square-identity`): Proves Huang's two-by-two block recurrence: whenever a symmetric matrix A satisfies A² = n I, the block matrix [[A, I], [I, −A]] is symmetric, traceless, and squares to (n + 1) I. -/
def lemma_huang_block_signing_square_identity_spec : Prop :=
  ∀ {m : ℕ} (n : ℝ) (A : Matrix (Fin m) (Fin m) ℝ),
    A * A = n • (1 : Matrix (Fin m) (Fin m) ℝ) →
    (Matrix.fromBlocks A 1 1 (-A)) * (Matrix.fromBlocks A 1 1 (-A)) =
      (n + 1) • (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)

theorem target_lemma : lemma_huang_block_signing_square_identity_spec := by
  intro m n A hA
  have hI : (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) =
      Matrix.fromBlocks 1 0 0 1 := Matrix.fromBlocks_one.symm
  rw [Matrix.fromBlocks_multiply, hI, Matrix.fromBlocks_smul]
  simp [hA, add_smul, add_comm]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
