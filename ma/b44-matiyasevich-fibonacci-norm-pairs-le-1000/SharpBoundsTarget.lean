/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b44-matiyasevich-fibonacci-norm-pairs-le-1000/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Interval

namespace SharpBounds

/-- Matiyasevich–Cassini Fibonacci Diophantine Pair Count #{(x, y) ∈ [1, 1000]² : |x² − xy − y²| = 1} ≤ C (Exact 15) (`|{(x,y) in [1, 1000]^2 : (x^2 - x*y - y^2)^2 = 1}| <= C  (20 -> sharp 15)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 1000 ×ˢ Finset.Icc 1 1000).filter (fun xy => ((xy.1 : ℤ) ^ 2 - (xy.1 : ℤ) * (xy.2 : ℤ) - (xy.2 : ℤ) ^ 2) ^ 2 = 1)).card : ℕ) : ℝ) ≤ C

private def pairs : Finset (ℕ × ℕ) := [(1,1),(2,1),(3,2),(5,3),(8,5),(13,8),(21,13),(34,21),(55,34),(89,55),(144,89),(233,144),(377,233),(610,377),(987,610)].toFinset

private theorem step_mem : ∀ p ∈ pairs, p.1+p.2 ≤ 1000 → (p.1+p.2,p.1) ∈ pairs := by
  decide +kernel

private theorem all_pairs (x : ℕ) :
    ∀ y : ℕ, 1 ≤ x → 1 ≤ y → x ≤ 1000 → y ≤ 1000 →
    ((x:ℤ)^2-(x:ℤ)*(y:ℤ)-(y:ℤ)^2)^2 = 1 → (x,y) ∈ pairs := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro y hx hy hxcap hycap h
    let E : ℤ := (x:ℤ)^2-(x:ℤ)*(y:ℤ)-(y:ℤ)^2
    have hs : E = 1 ∨ E = -1 := sq_eq_one_iff.mp h
    have hlow : -1 ≤ E := hs.elim (fun h => by omega) (fun h => by omega)
    have hx' : (1:ℤ) ≤ x := by exact_mod_cast hx
    have hy' : (1:ℤ) ≤ y := by exact_mod_cast hy
    have hxy : y ≤ x := by
      by_contra! H
      have hr : (x:ℤ)+1 ≤ y := by exact_mod_cast H
      have hy2 : (2:ℤ) ≤ y := by omega
      dsimp [E] at hlow
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ x by omega)
        (show (x:ℤ)-(y:ℤ) ≤ 0 by omega),
        mul_nonneg (show (0:ℤ) ≤ y by omega) (show (0:ℤ) ≤ (y:ℤ)-2 by omega)]
    by_cases hEq : x = y
    · subst y
      have he : x = 1 := by
        dsimp [E] at hlow
        by_contra! hne
        have hge : (2:ℤ) ≤ x := by omega
        nlinarith [mul_nonneg (show (0:ℤ) ≤ x by omega) (show (0:ℤ) ≤ (x:ℤ)-2 by omega)]
      subst x
      decide +kernel
    · have hlt : y < x := by omega
      have hdesc : ((y:ℤ)^2-(y:ℤ)*((x-y:ℕ):ℤ)-((x-y:ℕ):ℤ)^2)^2=1 := by
        rw [Nat.cast_sub hxy]
        have he : (y:ℤ)^2-(y:ℤ)*((x:ℤ)-(y:ℤ))-((x:ℤ)-(y:ℤ))^2 = -E := by
          dsimp [E]; ring
        rw [he,neg_sq]
        exact h
      have hm := ih y hlt (x-y) hy (by omega) hycap (by omega) hdesc
      simpa [Nat.add_sub_of_le hxy] using step_mem (y,x-y) hm (by simp; omega)

private theorem upper_count (M : ℤ) (hm : M ≤ 1000) :
    ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
      (fun xy => (xy.1^2-xy.1*xy.2-xy.2^2)^2=1)).card ≤ 15 := by
  have hc : pairs.card = 15 := by decide +kernel
  let S := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
      (fun xy => (xy.1^2-xy.1*xy.2-xy.2^2)^2=1)
  have h : S.card ≤ pairs.card := by
    apply Finset.card_le_card_of_injOn (fun xy : ℤ × ℤ => (xy.1.toNat,xy.2.toNat))
    · rintro ⟨x,y⟩ hn
      change (x,y) ∈ S at hn
      simp only [S,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at hn
      have hx : (x.toNat:ℤ) = x := Int.toNat_of_nonneg (by omega)
      have hy : (y.toNat:ℤ) = y := Int.toNat_of_nonneg (by omega)
      apply all_pairs x.toNat y.toNat (by omega) (by omega) (by omega) (by omega)
      simpa only [hx,hy] using hn.2
    · rintro ⟨a,b⟩ ha ⟨c,d⟩ hb he
      change (a,b) ∈ S at ha
      change (c,d) ∈ S at hb
      simp only [S,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at ha hb
      have hx : a.toNat = c.toNat := congrArg Prod.fst he
      have hy : b.toNat = d.toNat := congrArg Prod.snd he
      exact Prod.ext (by omega) (by omega)
  exact h.trans_eq hc

theorem target_bound : target_pred 15 := by
  have h := upper_count 1000 le_rfl
  unfold target_pred
  exact_mod_cast h

#print axioms target_bound

end SharpBounds
