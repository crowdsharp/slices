import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_delsarte_k1_krawtchouk_character_square/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Delsarte k = 1 Krawtchouk Sum-of-Squares Identity (∑_{u,v ∈ C} (n − 2 d_H(u,v)) = ∑_{i=1}^n (∑_{u∈C} (−1)^{u_i})² ≥ 0) (`lemma-delsarte-k1-krawtchouk-character-square`): Because (if u_i then −1 else 1) · (if v_i then −1 else 1) = (if u_i = v_i then +1 else −1), summing over i ∈ Fin n equals (n − d_H) − d_H = n − 2 d_H(u,v), immediately proving Delsarte's k = 1 moment is a sum of n squares (Plotkin's bound!)! -/
def lemma_delsarte_k1_krawtchouk_character_square_spec : Prop :=
  ∀ (n : ℕ) (Code : Finset (Fin n → Bool)),
    let dH := fun u v : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card
    (∑ u ∈ Code, ∑ v ∈ Code, ((n : ℤ) - 2 * (dH u v : ℤ))) =
      ∑ i : Fin n, (∑ u ∈ Code, (if u i then (-1 : ℤ) else 1)) ^ 2

private def Hamming {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ v i)).card

private def character (b : Bool) : ℤ := if b then -1 else 1

private theorem pair_moment {n : ℕ} (u v : Fin n → Bool) :
    (n : ℤ) - 2 * (Hamming u v : ℤ) = ∑ i : Fin n, character (u i) * character (v i) := by
  have h (i : Fin n) : character (u i) * character (v i) =
      1 - 2 * (if u i ≠ v i then 1 else 0) := by
    cases u i <;> cases v i <;> decide
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Hamming]

private theorem square_moment {n : ℕ} (Code : Finset (Fin n → Bool)) :
    (∑ u ∈ Code, ∑ v ∈ Code, ((n : ℤ) - 2 * (Hamming u v : ℤ))) =
      ∑ i : Fin n, (∑ u ∈ Code, character (u i)) ^ 2 := by
  simp only [pair_moment]
  calc
    _ = ∑ u ∈ Code, ∑ i : Fin n, ∑ v ∈ Code, character (u i) * character (v i) := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ i : Fin n, ∑ u ∈ Code, ∑ v ∈ Code, character (u i) * character (v i) :=
      Finset.sum_comm
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]

theorem target_lemma : lemma_delsarte_k1_krawtchouk_character_square_spec := by
  intro n Code
  exact square_moment Code

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
