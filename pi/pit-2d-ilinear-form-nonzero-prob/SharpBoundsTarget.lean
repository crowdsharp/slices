/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Pit2dIlinearFormNonzeroProbBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Pit2dIlinearFormNonzeroProbBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pi/pit-2d-ilinear-form-nonzero-prob/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Randomized PIT Non-Vanishing Survival Fraction for Non-Zero Linear Forms on S² (|S| = 4 ⇒ Pr[a x + b y ≠ 0] ≥ C = 3/4) (`pit-2d-ilinear-form-nonzero-prob`):
    Exact sharp non-vanishing survival probability C = 3/4 for non-zero bivariate linear forms on 4x4 grids. -/
def Pit2dIlinearFormNonzeroProbBound (C : ℝ) : Prop :=
  ∀ (a b : ℝ) (S : Finset ℝ),
    (a ≠ 0 ∨ b ≠ 0) → S.card = 4 →
    C * 16 ≤ (((S.product S).filter (fun p => a * p.1 + b * p.2 ≠ 0)).card : ℝ)

theorem target_bound : Pit2dIlinearFormNonzeroProbBound (3/4) := by
  intro a b S h hs
  let Z := (S.product S).filter (fun p => a*p.1+b*p.2=0)
  have hz : Z.card ≤ S.card := by
    rcases h with ha|hb
    · apply Finset.card_le_card_of_injOn Prod.snd
      · intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      · intro p hp q hq he
        have ep := (Finset.mem_filter.mp hp).2
        have eq := (Finset.mem_filter.mp hq).2
        have hsub : a*(p.1-q.1)=0 := by rw [mul_sub]; linarith only [ep,eq,show b*p.2=b*q.2 by rw [he]]
        exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left ha)) he
    · apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p hp q hq he
        have ep := (Finset.mem_filter.mp hp).2
        have eq := (Finset.mem_filter.mp hq).2
        have hsub : b*(p.2-q.2)=0 := by rw [mul_sub]; linarith only [ep,eq,show a*p.1=a*q.1 by rw [he]]
        exact Prod.ext he (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hb))
  have hp := Finset.card_filter_add_card_filter_not (s:=S.product S) (p:=fun p => a*p.1+b*p.2=0)
  have hprod : (S.product S).card = 16 := by
    change (S ×ˢ S).card = 16
    rw [Finset.card_product,hs]
  rw [hprod] at hp
  have hh : 12 ≤ ((S.product S).filter (fun p => a*p.1+b*p.2≠0)).card := by
    change Z.card + ((S.product S).filter (fun p => a*p.1+b*p.2≠0)).card = 16 at hp
    omega
  norm_num
  exact_mod_cast hh

theorem coefficient_ceiling (C : ℝ) (h : Pit2dIlinearFormNonzeroProbBound C) : C ≤ 3/4 := by
  let S : Finset ℝ := {0,1,2,3}
  have hs : S.card=4 := by
    norm_num [S,Finset.card_insert_of_notMem]
  have hz : ((S.product S).filter (fun p : ℝ × ℝ => 1*p.1+0*p.2≠0)) =
      (S.erase 0).product S := by
    ext p
    rw [Finset.mem_filter]
    change (p ∈ S ×ˢ S ∧ 1*p.1+0*p.2≠0) ↔ p ∈ (S.erase 0) ×ˢ S
    simp only [Finset.mem_product,one_mul,zero_mul,add_zero,Finset.mem_erase]
    tauto
  have hc := h 1 0 S (Or.inl (by norm_num)) hs
  have hprod : ((S.erase 0).product S).card = 12 := by
    change ((S.erase 0) ×ˢ S).card = 12
    rw [Finset.card_product,Finset.card_erase_of_mem (by simp [S]),hs]
  rw [hz,hprod] at hc
  norm_num at hc ⊢
  linarith only [hc]

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
