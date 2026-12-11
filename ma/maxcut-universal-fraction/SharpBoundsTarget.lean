import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MaxcutUniversalFractionBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MaxcutUniversalFractionBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/maxcut-universal-fraction/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Universal Undirected Graph Max-Cut Total-Weight Fraction (`maxcut-universal-fraction`):
    Exact universal fraction C = 1/2 of total weight guaranteed in a graph cut (Erdős 1965). -/
def MaxcutUniversalFractionBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (w : Fin n → Fin n → ℝ),
    (∀ u v : Fin n, 0 ≤ w u v ∧ w u v = w v u) →
    (∀ u : Fin n, w u u = 0) →
    ∃ S : Fin n → Bool,
      C * (∑ u : Fin n, ∑ v : Fin n, w u v) ≤
        ∑ u : Fin n, ∑ v : Fin n, (if S u ≠ S v then w u v else 0)

theorem target_bound : MaxcutUniversalFractionBound (1/2) := by
  classical
  intro n w _ hloop
  let W (S : Fin n → Bool) := ∑ u : Fin n, ∑ v : Fin n, if S u ≠ S v then w u v else 0
  let count : ℝ := Fintype.card (Fin n → Bool)
  have hedge (u v : Fin n) :
      2 * (∑ S : Fin n → Bool, if S u ≠ S v then w u v else 0) = count * w u v := by
    by_cases huv : u = v
    · subst v
      simp [hloop]
    let F (S : Fin n → Bool) := if S u ≠ S v then w u v else 0
    let flip (S : Fin n → Bool) (i : Fin n) := if i = u then ! S i else S i
    have hinv : Function.Involutive flip := by
      intro S
      funext i
      by_cases h : i = u <;> simp [flip, h]
    let e : (Fin n → Bool) ≃ (Fin n → Bool) := ⟨flip, flip, hinv, hinv⟩
    have hperm : (∑ S : Fin n → Bool, F (flip S)) = ∑ S : Fin n → Bool, F S :=
      Equiv.sum_comp e F
    have hflip (S : Fin n → Bool) : F S + F (flip S) = w u v := by
      simp only [F, flip, ite_eq_right (Ne.symm huv)]
      cases S u <;> cases S v <;> simp
    calc
      2 * (∑ S : Fin n → Bool, F S) = ∑ S : Fin n → Bool, (F S + F (flip S)) := by
        rw [Finset.sum_add_distrib, hperm, two_mul]
      _ = ∑ _S : Fin n → Bool, w u v := Finset.sum_congr rfl (fun S _ => hflip S)
      _ = count * w u v := by simp only [count, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htotal : 2 * (∑ S : Fin n → Bool, W S) = count * (∑ u : Fin n, ∑ v : Fin n, w u v) := by
    unfold W
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun v _ => by simpa only [Finset.mul_sum] using hedge u v)
  obtain ⟨S, _, hS⟩ := Finset.exists_max_image Finset.univ W Finset.univ_nonempty
  have hmax : (∑ T : Fin n → Bool, W T) ≤ count * W S := calc
    _ ≤ ∑ _T : Fin n → Bool, W S := Finset.sum_le_sum hS
    _ = _ := by simp only [count, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcount : 0 < count := by
    exact Nat.cast_pos.mpr (Fintype.card_pos (α := Fin n → Bool))
  refine ⟨S, (mul_le_mul_iff_of_pos_left hcount).mp ?_⟩
  change count * ((1 / 2 : ℝ) * (∑ u : Fin n, ∑ v : Fin n, w u v)) ≤ count * W S
  nlinarith only [htotal, hmax]

end SharpBounds

#print axioms SharpBounds.target_bound
