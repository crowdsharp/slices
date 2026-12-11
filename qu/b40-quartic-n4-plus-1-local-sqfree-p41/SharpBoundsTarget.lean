import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under qu/b40-quartic-n4-plus-1-local-sqfree-p41/ (exclude .lake/) -/


namespace SharpBounds

/-- Truncated Local Squarefree Euler Factor ∏_{p ≤ 41} (1 − ρ_{n⁴+1}(p²) / p²) ≤ C (`prod_{p <= 41 prime} (1 - |{0 <= a < p^2 : p^2 | (a^4 + 1)}| / p^2) <= C  (1 -> sharp 477945/485809)`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 2 41).filter Nat.Prime).prod (fun p => (1 : ℝ) - ((((Finset.Icc 0 (p ^ 2 - 1)).filter (fun a => (a ^ 4 + 1) % (p ^ 2) = 0)).card : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ))) ≤ C

private def localRoots (p : ℕ) : Finset ℕ :=
  (Finset.Icc 0 (p ^ 2 - 1)).filter (fun a => (a ^ 4 + 1) % (p ^ 2) = 0)

private noncomputable def localWeight (p : ℕ) : ℝ :=
  1 - (localRoots p).card / ((p ^ 2 : ℕ) : ℝ)

private theorem localWeight_nonneg {p : ℕ} (hp : 0 < p) : 0 ≤ localWeight p := by
  have hp2 : 0 < p ^ 2 := pow_pos hp _
  have hsize : (Finset.Icc 0 (p ^ 2 - 1)).card = p ^ 2 := by
    rw [Nat.card_Icc, Nat.sub_zero]
    omega
  have hc : (localRoots p).card ≤ p ^ 2 := by
    unfold localRoots
    exact le_trans (Finset.card_filter_le _ _) hsize.le
  have hcReal : ((localRoots p).card : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
  have hpos : 0 < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hp2
  exact sub_nonneg.mpr ((div_le_one hpos).mpr hcReal)

private theorem localWeight_le_one (p : ℕ) : localWeight p ≤ 1 := by
  apply sub_le_self
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem rootsAt17 : 4 ≤ (localRoots 17).card := by
  let w : Finset ℕ := {110, 134, 155, 179}
  have hw : w ⊆ localRoots 17 := by
    intro a ha
    simp only [w, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide⟩
  exact (show 4 ≤ w.card by decide).trans (Finset.card_le_card hw)

private theorem rootsAt41 : 4 ≤ (localRoots 41).card := by
  let w : Finset ℕ := {776, 834, 847, 905}
  have hw : w ⊆ localRoots 41 := by
    intro a ha
    simp only [w, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide⟩
  exact (show 4 ≤ w.card by decide).trans (Finset.card_le_card hw)

private theorem localWeight_le_of_roots {p k : ℕ} (hc : k ≤ (localRoots p).card) :
    localWeight p ≤ 1 - (k : ℝ) / ((p ^ 2 : ℕ) : ℝ) := by
  have hcReal : (k : ℝ) ≤ (localRoots p).card := by exact_mod_cast hc
  exact sub_le_sub_left (div_le_div_of_nonneg_right hcReal (Nat.cast_nonneg _)) 1

theorem target_bound : target_pred (477945/485809) := by
  change ((Finset.Icc 2 41).filter Nat.Prime).prod localWeight ≤ _
  have hs : ({17, 41} : Finset ℕ) ⊆ (Finset.Icc 2 41).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide +kernel
  have hprod := Finset.prod_le_prod_of_subset_of_le_one₀ (f := localWeight) hs
    (fun p hp => localWeight_nonneg ((Finset.mem_filter.mp hp).2.pos))
    (fun p _ _ => localWeight_le_one p)
  refine hprod.trans ?_
  have hpair : ({17, 41} : Finset ℕ).prod localWeight = localWeight 17 * localWeight 41 := by
    norm_num [Finset.prod_insert]
  rw [hpair]
  have ha := localWeight_le_of_roots rootsAt17
  have hb := localWeight_le_of_roots rootsAt41
  exact (mul_le_mul ha hb (localWeight_nonneg (by decide)) (by norm_num)).trans (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
