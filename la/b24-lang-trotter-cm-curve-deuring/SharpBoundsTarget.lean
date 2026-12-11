import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every odd prime `p ≡ 3 (mod 4)`, the affine point count
    `#{(x, y) ∈ (ZMod p)² : y² = x³ - x}` equals `p` (so `#E(𝔽_p) = p + 1`, i.e., `a_p = 0`; `M = 4`). -/
def B24LangTrotterCmCurveDeuringBound (M : ℝ) : Prop :=
  M = 4 ∧ ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
    ((Finset.univ.filter (fun q : ZMod p × ZMod p => q.2 ^ 2 = q.1 ^ 3 - q.1)).card) = p

end SharpBounds

namespace SharpBounds

private theorem count_affine (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (f : ZMod p → ZMod p) :
    (((Finset.univ.filter (fun q : ZMod p × ZMod p => q.2 ^ 2 = f q.1)).card : ℕ) : ℤ) =
      ∑ x : ZMod p, (quadraticChar (ZMod p) (f x) + 1) := by
  classical
  rw [Finset.natCast_card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← quadraticChar_card_sqrts ((ZMod.ringChar_zmod_n p).substr hp), Set.toFinset_ofPred,
    Finset.natCast_card_filter]

theorem target_bound : B24LangTrotterCmCurveDeuringBound (4) := by
  refine ⟨rfl, ?_⟩
  intro p _ hp
  have hp2 : p ≠ 2 := by omega
  let f (x : ZMod p) := x^3-x
  change (Finset.univ.filter (fun q : ZMod p × ZMod p => q.2 ^ 2 = f q.1)).card = p
  have hminus : quadraticChar (ZMod p) (-1) = -1 := by
    have h := legendreSym.at_neg_one (p := p) hp2
    rw [ZMod.χ₄_nat_eq_if_mod_four p, hp, if_neg (by omega : p % 2 ≠ 0),
      if_neg (by decide : (3 : ℕ) ≠ 1)] at h
    simpa only [legendreSym, Int.cast_neg, Int.cast_one] using h
  have hflip (x : ZMod p) : quadraticChar (ZMod p) (f (-x)) =
      -quadraticChar (ZMod p) (f x) := by
    rw [show f (-x) = -1 * f x by dsimp [f]; ring, map_mul, hminus, neg_one_mul]
  have hsum : (∑ x : ZMod p, quadraticChar (ZMod p) (f x)) = 0 := by
    have he : (∑ x : ZMod p, quadraticChar (ZMod p) (f x)) =
        ∑ x : ZMod p, quadraticChar (ZMod p) (f (-x)) := by
      exact Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun x => by simp)
    simp_rw [hflip, Finset.sum_neg_distrib] at he
    omega
  apply Int.ofNat.inj
  change (((Finset.univ.filter (fun q : ZMod p × ZMod p => q.2 ^ 2 = f q.1)).card : ℕ) : ℤ) = (p : ℤ)
  rw [count_affine p hp2, Finset.sum_add_distrib, hsum, zero_add]
  simp [ZMod.card]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
