/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_vdw_2x2_exact_quadratic_permanent/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Van der Waerden n = 2 Exact Identity (perm([[t, 1−t], [1−t, t]]) = 1/2 + 2(t − 1/2)² ≥ 1/2) (`lemma-vdw-2x2-exact-quadratic-permanent`): Every 2 × 2 doubly stochastic matrix has the form [[t, 1−t], [1−t, t]] with permanent t² + (1−t)² = 1/2 + 2(t − 1/2)² ≥ 1/2, uniquely minimized at t = 1/2. -/
def lemma_vdw_2x2_exact_quadratic_permanent_spec : Prop :=
  ∀ M : Fin 2 → Fin 2 → ℝ,
    (∀ i : Fin 2, ∑ j : Fin 2, M i j = 1) →
    (∀ j : Fin 2, ∑ i : Fin 2, M i j = 1) →
    (∑ σ : Equiv.Perm (Fin 2), ∏ i : Fin 2, M i (σ i)) =
      (1 / 2 : ℝ) + 2 * ((M 0 0 - (1 / 2 : ℝ)) ^ 2)

private def permTwo (i : Fin 2) : Equiv.Perm (Fin 2) :=
  if i = 0 then Equiv.refl _ else Equiv.swap 0 1

private theorem permTwo_inj : Function.Injective permTwo := by
  unfold Function.Injective
  decide +kernel

private theorem quadratic_permanent (M : Fin 2 → Fin 2 → ℝ)
    (hr : ∀ i, ∑ j, M i j = 1) (hc : ∀ j, ∑ i, M i j = 1) :
    (∑ σ : Equiv.Perm (Fin 2), ∏ i : Fin 2, M i (σ i)) =
      (1/2 : ℝ)+2*(M 0 0-1/2)^2 := by
  let e := Equiv.ofBijective permTwo
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨permTwo_inj,by simp [Fintype.card_perm,Nat.factorial]⟩)
  have h := (Fintype.sum_equiv e (fun i => ∏ j, M j (permTwo i j))
    (fun σ : Equiv.Perm (Fin 2) => ∏ j, M j (σ j)) (fun _ => rfl)).symm
  rw [h]
  have ha := hr 0
  have hb := hr 1
  have hc' := hc 0
  simp only [Fin.sum_univ_two] at ha hb hc'
  have h01 : M 0 1 = 1-M 0 0 := by linarith
  have h10 : M 1 0 = 1-M 0 0 := by linarith
  have h11 : M 1 1 = M 0 0 := by linarith
  have hp00 : permTwo 0 0 = 0 := by decide
  have hp01 : permTwo 0 1 = 1 := by decide
  have hp10 : permTwo 1 0 = 1 := by decide
  have hp11 : permTwo 1 1 = 0 := by decide
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, hp00,hp01,hp10,hp11,h01,h10,h11]
  ring

theorem target_lemma : lemma_vdw_2x2_exact_quadratic_permanent_spec := quadratic_permanent

#print axioms target_lemma

end CrowdSharp.Lemmas
