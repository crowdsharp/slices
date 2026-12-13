import MdsMainCodingDag.Specs
import Mathlib.Data.Fin.Embedding
import Mathlib.Algebra.Field.Basic

open scoped Classical

namespace MdsMainCodingDag.BushClassicalMdsUpperBoundWitness

private theorem shorten {F : Type} [Field F] {n k : ℕ} (hkn : k ≤ n)
    (G : Matrix (Fin (k + 1)) (Fin (n + 1)) F)
    (hG : Specs.IsMdsGeneratorMatrix F (n + 1) (k + 1) G) :
    ∃ H : Matrix (Fin k) (Fin n) F, Specs.IsMdsGeneratorMatrix F n k H := by
  classical
  let initial : Fin (k + 1) ↪ Fin (n + 1) := Fin.castLEEmb (Nat.succ_le_succ hkn)
  have hex : ∃ p, G p 0 ≠ 0 := by
    by_contra! h
    apply hG initial
    apply Matrix.det_eq_zero_of_column_eq_zero 0
    intro i
    exact h i
  obtain ⟨p, hp⟩ := hex
  let σ := Equiv.swap (0 : Fin (k + 1)) p
  let R := G.submatrix σ id
  have hR00 : R 0 0 ≠ 0 := by simpa [R, σ] using hp
  have hR : Specs.IsMdsGeneratorMatrix F (n + 1) (k + 1) R := by
    intro cols
    change ((G.submatrix id cols).submatrix σ id).det ≠ 0
    rw [Matrix.det_permute]
    have hunit : IsUnit ((↑(Equiv.Perm.sign σ) : ℤ) : F) :=
      (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom F)
    exact mul_ne_zero hunit.ne_zero (hG cols)
  let c (i : Fin (k + 1)) : F := if i = 0 then 0 else -(R i 0 / R 0 0)
  let N : Matrix (Fin (k + 1)) (Fin (n + 1)) F := fun i j => R i j + c i * R 0 j
  have hzero (i : Fin k) : N i.succ 0 = 0 := by
    simp [N, c, Fin.succ_ne_zero, div_mul_cancel₀ _ hR00]
  let H := N.submatrix Fin.succ Fin.succ
  refine ⟨H, ?_⟩
  intro cols
  let f : Fin (k + 1) → Fin (n + 1) := Fin.cases 0 (Fin.succ ∘ cols)
  have hinj : Function.Injective f := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro _; rfl
    · intro h
      have hx : 0 = (cols j).succ := h
      exact (Fin.succ_ne_zero _ hx.symm).elim
    · intro h
      have hx : (cols i).succ = 0 := h
      exact (Fin.succ_ne_zero _ hx).elim
    · intro h
      have hx : (cols i).succ = (cols j).succ := h
      exact congrArg Fin.succ (cols.injective (Fin.succ_injective _ hx))
  let extCols : Fin (k + 1) ↪ Fin (n + 1) := ⟨f, hinj⟩
  let B := N.submatrix id extCols
  have hBdet : B.det = (R.submatrix id extCols).det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun _ _ => rfl)
  have hBzero (i : Fin k) : B i.succ 0 = 0 := hzero i
  have hminor : B.submatrix Fin.succ Fin.succ = H.submatrix id cols := rfl
  intro hbad
  apply hR extCols
  rw [← hBdet, Matrix.det_succ_column B 0, Fin.sum_univ_succ]
  simp [hBzero, hminor, hbad]

theorem bush_mds_upper_bound_ok : MdsMainCodingDag.Specs.BushClassicalMdsUpperBoundWitnessSpec := by
  intro h₂ F _ _ n k
  induction k generalizing n with
  | zero =>
    intro _ hk _
    omega
  | succ k ih =>
    intro G hk hG
    by_cases hsmall : k ≤ 1
    · have hdim : k = 1 := by omega
      subst k
      exact (h₂ F n G hG).trans (by omega)
    · have hk₂ : 2 ≤ k := by omega
      by_cases hkn : k + 1 ≤ n
      · cases n with
        | zero => omega
        | succ n =>
          obtain ⟨H, hH⟩ := shorten (Nat.le_of_succ_le_succ hkn) G hG
          have hbound := ih n H hk₂ hH
          omega
      · omega

end MdsMainCodingDag.BushClassicalMdsUpperBoundWitness
