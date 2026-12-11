/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b49-happy-ending-es5-exact/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Erdős–Szekeres Happy Ending `ES(5) ≥ C`:
    existence of `N` points (`C ≤ N + 1`) in general position in `ℝ²` (no 3 collinear)
    such that no 5 points are in strictly convex position. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (N : ℕ) (P : Fin N → ℝ × ℝ),
    C ≤ (N : ℝ) + 1 ∧
    (∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      ((P j).1 - (P i).1) * ((P k).2 - (P i).2) ≠ ((P k).1 - (P i).1) * ((P j).2 - (P i).2)) ∧
    ¬ ∃ (f : Fin 5 ↪ Fin N),
      ∀ a : Fin 5, ∀ b : Fin 5, a ≠ b →
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          ∀ c : Fin 5, c ≠ a → c ≠ b →
            0 < s * (((P (f b)).1 - (P (f a)).1) * ((P (f c)).2 - (P (f a)).2) -
                     ((P (f c)).1 - (P (f a)).1) * ((P (f b)).2 - (P (f a)).2))

private def pos (u : Fin 8) : ℝ := u.val

private def P (u : Fin 8) : ℝ × ℝ := (pos u, pos u ^ 2)

private def turn (a b c : Fin 8) : ℝ :=
  ((P b).1-(P a).1)*((P c).2-(P a).2) - ((P c).1-(P a).1)*((P b).2-(P a).2)

private theorem turn_factor (a b c : Fin 8) :
    turn a b c = (pos b - pos a) * (pos c - pos a) * (pos c - pos b) := by
  dsimp [turn, P]
  ring

private theorem pos_mono : StrictMono pos := by
  intro u v huv
  unfold pos
  exact_mod_cast (show u.val < v.val from huv)

private theorem pos_ne {u v : Fin 8} (h : u ≠ v) : pos u ≠ pos v := by
  intro hh
  apply h
  apply Fin.ext
  unfold pos at hh
  exact_mod_cast hh

theorem target_bound : target_pred 9 := by
  refine ⟨8, P, by norm_num, ?_, ?_⟩
  · intro a b c hab hac hbc he
    have hzero : turn a b c = 0 := sub_eq_zero.mpr he
    rw [turn_factor] at hzero
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (pos_ne hab.symm))
      (sub_ne_zero.mpr (pos_ne hac.symm))) (sub_ne_zero.mpr (pos_ne hbc.symm))) hzero
  rintro ⟨f, hf⟩
  let S : Finset (Fin 8) := Finset.univ.map f
  have hS : S.card = 5 := by simp [S]
  let g := S.orderEmbOfFin hS
  have hpres (i : Fin 5) : ∃ j : Fin 5, f j = g i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp (S.orderEmbOfFin_mem hS i)
    exact ⟨j, hj⟩
  obtain ⟨a, ha⟩ := hpres 0
  obtain ⟨c, hc⟩ := hpres 1
  obtain ⟨b, hb⟩ := hpres 2
  obtain ⟨d, hd⟩ := hpres 3
  have hac : f a < f c := by rw [ha,hc]; exact g.strictMono (by decide : (0 : Fin 5) < 1)
  have hcb : f c < f b := by rw [hc,hb]; exact g.strictMono (by decide : (1 : Fin 5) < 2)
  have hbd : f b < f d := by rw [hb,hd]; exact g.strictMono (by decide : (2 : Fin 5) < 3)
  have hab : f a < f b := hac.trans hcb
  have had : f a < f d := hab.trans hbd
  obtain ⟨s, hsgn, hside⟩ := hf a b (fun he => hab.ne (congrArg f he))
  have h₁ := hside c (fun he => hac.ne' (congrArg f he)) (fun he => hcb.ne (congrArg f he))
  have h₂ := hside d (fun he => had.ne' (congrArg f he)) (fun he => hbd.ne' (congrArg f he))
  change 0 < s * turn (f a) (f b) (f c) at h₁
  change 0 < s * turn (f a) (f b) (f d) at h₂
  have ht₁ : turn (f a) (f b) (f c) < 0 := by
    rw [turn_factor]
    exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (pos_mono hab)) (sub_pos.mpr (pos_mono hac)))
      (sub_neg.mpr (pos_mono hcb))
  have ht₂ : 0 < turn (f a) (f b) (f d) := by
    rw [turn_factor]
    exact mul_pos (mul_pos (sub_pos.mpr (pos_mono hab)) (sub_pos.mpr (pos_mono had)))
      (sub_pos.mpr (pos_mono hbd))
  rcases hsgn with rfl | rfl <;> linarith only [h₁, h₂, ht₁, ht₂]

#print axioms target_bound

end SharpBounds
