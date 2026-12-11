module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cm/b34-cm-elliptic-y2-x3-x-supersingular-mod4/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Exact Modulus m = 4 Classifying Supersingular Primes p ≡ 3 (mod C) for the Gauss CM Curve E : y² = x³ − x. -/
def target_pred (C : ℝ) : Prop :=
  2 ≤ C ∧ ∀ (p : ℕ) [NeZero p], p.Prime → 3 ≤ p → p % ⌊C⌋₊ = 3 →
    (((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun pt => pt.2 ^ 2 = pt.1 ^ 3 - pt.1)).card : ℝ) = (p : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (4) := by
  unfold target_pred
  refine ⟨by norm_num,?_⟩
  intro p _ hp h3 hmod
  have hm : p % 4 = 3 := by norm_num at hmod ⊢; exact hmod
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let A := ZMod p
  let f (x : A) := x ^ 3 - x
  have h_f (x : A) : f (-x) = -(f x) := by dsimp [f]; ring
  have hz : quadraticChar A (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
    (fun hs => (ZMod.exists_sq_eq_neg_one_iff.mp hs) hm)
  have hc2 : ringChar A ≠ 2 := by
    change ringChar (ZMod p) ≠ 2
    rw [ZMod.ringChar_zmod_n]
    omega
  let e : A ≃ A :=
    ⟨fun x => -x, fun x => -x, fun x => neg_neg x, fun x => neg_neg x⟩
  have hneg (x : A) : quadraticChar A (f (e x)) = - quadraticChar A (f x) := by
    change quadraticChar A (f (-x)) = _
    rw [h_f, ← neg_one_mul, map_mul, hz, neg_one_mul]
  have hh := e.sum_comp (fun x => quadraticChar A (f x))
  simp only [hneg, Finset.sum_neg_distrib] at hh
  have hzsum : (∑ x : A, quadraticChar A (f x)) = 0 := by omega
  have hc : ((Finset.univ : Finset (A × A)).filter (fun pt => pt.2 ^ 2 = f pt.1)).card =
      ∑ x : A, ((Finset.univ : Finset A).filter (fun y => y ^ 2 = f x)).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  have hr (x : A) : (((Finset.univ : Finset A).filter (fun y => y ^ 2 = f x)).card : ℤ) =
      quadraticChar A (f x) + 1 := by
    simpa using quadraticChar_card_sqrts hc2 (f x)
  have h_int : (((Finset.univ : Finset (A × A)).filter (fun pt => pt.2 ^ 2 = f pt.1)).card : ℤ) = p := by
    rw [hc, Nat.cast_sum]
    simp only [hr, Finset.sum_add_distrib, hzsum, zero_add, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    exact_mod_cast ZMod.card p
  exact_mod_cast h_int

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
