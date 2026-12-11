import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Dyadic Factor Lemma for Sign-Matrix Determinants (M ∈ {±1}^{(n+1)×(n+1)} ⟹ 2ⁿ ∣ det M) (`lemma-hadamard-sign-det-dyadic-divisibility`): Proves that every (n + 1) × (n + 1) {±1}-matrix has integer determinant divisible by 2ⁿ, establishing integrality of Orrick–Solomon's normalized determinant Δ(n + 1) = |det M| / 2ⁿ. -/
def lemma_hadamard_sign_det_dyadic_divisibility_spec : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ),
    (∀ i j : Fin (n + 1), M i j = 1 ∨ M i j = -1) →
    ((2 : ℤ) ^ n) ∣ Matrix.det M

theorem target_lemma : lemma_hadamard_sign_det_dyadic_divisibility_spec := by
  intro n M h
  classical
  let A (s : Finset (Fin (n+1))) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    fun i j => if j∈s then M i j+M i 0 else M i j
  have same (s : Finset (Fin (n+1))) (hz : 0∉s) : (A s).det=M.det := by
    induction s using Finset.induction_on with
    | empty =>
      have e : A ∅=M := by ext; simp [A]
      rw [e]
    | @insert j s hj ih =>
      have j0 : j≠0 := by intro e; subst j; exact hz (Finset.mem_insert_self _ _)
      have h0 : (0:Fin (n+1))∉s := fun he => hz (Finset.mem_insert_of_mem he)
      have step : A (insert j s)=(A s).updateCol j (fun i => (A s) i j+(A s) i 0) := by
        ext i x
        by_cases e : x=j
        · subst x; rw [Matrix.updateCol_self]; simp [A,hj,h0]
        · rw [Matrix.updateCol_ne e]; simp [A,e]
      rw [step,Matrix.det_updateCol_add_self _ j0,ih h0]
  let S := Finset.univ.erase (0:Fin (n+1))
  let v (j : Fin (n+1)) : ℤ := if j=0 then 1 else 2
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := fun i j =>
    if j=0 then M i j else (M i j+M i 0)/2
  have eqn : A S=Matrix.of (fun i j => v j * B i j) := by
    ext i j
    by_cases e : j=0
    · subst j; simp [S,A,v,B]
    · simp [S,A,v,B,e]
      rcases h i j with hx|hx <;> rcases h i 0 with hy|hy <;> rw [hx,hy] <;> decide
  have dc := congrArg Matrix.det eqn
  rw [same S (Finset.notMem_erase _ _),Matrix.det_mul_row] at dc
  have vd : (∏ j, v j)=2^n := by
    rw [Fin.prod_univ_succ]
    simp [v,Fin.succ_ne_zero]
  exact ⟨B.det,by simpa only [vd] using dc⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
