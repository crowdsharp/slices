import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Finset.Card

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma_huang_signed_adj_q3/ -/



namespace CrowdSharp.Lemmas

/-- Huang's Signed Adjacency Matrix on Q_3: A² = 3 I_8 -/
noncomputable def lemma_huang_signed_adj_q3_spec : Prop :=
  ∃ A : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℤ,
    (∀ x y, A x y = A y x) ∧
    (∀ x y, A x y ≠ 0 → (Finset.univ.filter (fun i : Fin 3 => x i ≠ y i)).card = 1 ∧ (A x y = 1 ∨ A x y = -1)) ∧
    A * A = (3 : ℤ) • (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℤ)

theorem target_lemma : lemma_huang_signed_adj_q3_spec := by
  let A : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℤ := fun x y =>
    ∑ i : Fin 3, if Function.update x i (!x i)=y then
      (-1:ℤ)^((Finset.univ.filter (fun j : Fin 3 => j<i ∧ x j=true)).card) else 0
  refine ⟨A,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · have h : ∀ x y, (A*A) x y = ((3:ℤ) • (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℤ)) x y := by
      decide +kernel
    exact funext fun x => funext fun y => h x y

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
