import FkgLatticeCorrelationDag.Specs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace FkgLatticeCorrelationDag.HarrisHypercubeInductionWitness

private theorem sum_head {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    (∑ x, f x) = ∑ z : (Fin n → Bool), (f (Fin.cons false z) + f (Fin.cons true z)) := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n+1) → Bool) := Fin.consEquiv (fun _ => Bool)
  have h := e.sum_comp f
  rw [Fintype.sum_prod_type_right] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro z _
  simp [e, Fin.consEquiv_apply, add_comm]
theorem harris_fkg_ind_ok : FkgLatticeCorrelationDag.Specs.HarrisHypercubeInductionWitnessSpec := by
  classical
  intro n
  induction n with
  | zero =>
    intro f g _
    let : Unique (Fin 0 → Bool) :=
      ⟨⟨fun i => Fin.elim0 i⟩, fun x => funext fun i => Fin.elim0 i⟩
    simp
  | succ n ih =>
    intro f g hf
    let F (z : Fin n → Bool) := f (Fin.cons false z) + f (Fin.cons true z)
    let G (z : Fin n → Bool) := g (Fin.cons false z) + g (Fin.cons true z)
    have hslice (b : Bool) (u v : Fin n → Bool)
        (h : ∀ j, u j = true → v j = true) :
        f (Fin.cons b u) ≤ f (Fin.cons b v) ∧ g (Fin.cons b u) ≤ g (Fin.cons b v) := by
      apply hf
      intro i
      refine Fin.cases (by simp) (fun j => ?_) i
      simpa only [Fin.cons_succ] using h j
    have hmono (u v : Fin n → Bool) (h : ∀ j, u j = true → v j = true) :
        F u ≤ F v ∧ G u ≤ G v :=
      ⟨add_le_add (hslice false u v h).1 (hslice true u v h).1,
        add_le_add (hslice false u v h).2 (hslice true u v h).2⟩
    have hpair (z : Fin n → Bool) :
        F z * G z ≤ 2 * (f (Fin.cons false z) * g (Fin.cons false z) +
          f (Fin.cons true z) * g (Fin.cons true z)) := by
      have hhead : f (Fin.cons false z) ≤ f (Fin.cons true z) ∧
          g (Fin.cons false z) ≤ g (Fin.cons true z) :=
        hf _ _ (fun i => Fin.cases (by simp) (fun j => by simp) i)
      dsimp [F,G]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hhead.1) (sub_nonneg.mpr hhead.2)]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun z _ => hpair z)
    rw [← Finset.mul_sum] at hsum
    rw [sum_head f, sum_head g, sum_head (fun x => f x * g x)]
    calc
      _ ≤ (2 : ℝ)^n * (∑ z, F z * G z) := ih F G hmono
      _ ≤ (2 : ℝ)^n * (2 * ∑ z, (f (Fin.cons false z) * g (Fin.cons false z) +
          f (Fin.cons true z) * g (Fin.cons true z))) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg (by norm_num) _)
      _ = _ := by rw [pow_succ, mul_assoc]

end FkgLatticeCorrelationDag.HarrisHypercubeInductionWitness
