import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.RademacherHalfMassRadiusBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : RademacherHalfMassRadiusBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/rademacher-half-mass-chebyshev-radius/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Rademacher Median Concentration Radius (Pr[|∑ ε_i a_i| ≤ C · ‖a‖₂] ≥ 1/2, Chebyshev √2 → Tomaszewski 1) (`rademacher-half-mass-chebyshev-radius`):
    Smallest universal radius C ≥ 1 such that at least half of all sign vectors ε ∈ {±1}ⁿ satisfy |∑ ε_i a_i| ≤ C whenever ∑ a_i² ≤ 1. -/
def RademacherHalfMassRadiusBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (∑ i : Fin n, (a i) ^ 2) ≤ 1 →
    (2 ^ n : ℝ) ≤ 2 * ((Finset.univ.filter (fun ε : Fin n → Bool =>
      |∑ i : Fin n, (if ε i then a i else -(a i))| ≤ C)).card : ℝ)

private theorem sign_cube_second_moment (n : ℕ) (a : Fin n → ℝ) :
    (∑ ε : Fin n → Bool, (∑ i : Fin n, (if ε i then a i else -(a i))) ^ 2) =
      (2 ^ n : ℝ) * (∑ i : Fin n, (a i) ^ 2) := by
  induction n with
  | zero => simp only [Fin.sum_univ_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero]
  | succ n ih =>
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun ε => (ε 0, fun i => ε i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun ε => by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact Fin.cons_zero _ _
          · exact Fin.cons_succ _ _ _
        right_inv := fun p => by
          apply Prod.ext
          · simp only [Fin.cons_zero]
          · funext i
            simp only [Fin.cons_succ] }
    let b (ε : Fin n → Bool) := ∑ i, if ε i then a i.succ else -(a i.succ)
    calc
      _ = ∑ p : Bool × (Fin n → Bool), ((if p.1 then a 0 else -(a 0)) + b p.2) ^ 2 := by
        apply Fintype.sum_equiv e
        intro ε
        rw [Fin.sum_univ_succ]
        rfl
      _ = ∑ ε : Fin n → Bool, ((a 0 + b ε)^2 + (-a 0 + b ε)^2) := by
        rw [Fintype.sum_prod_type_right]
        simp only [Fintype.sum_bool, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false]
      _ = ∑ ε : Fin n → Bool, (2 * (a 0)^2 + 2 * (b ε)^2) := by
        apply Finset.sum_congr rfl
        intro ε _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum]
        have hsum : (∑ ε : Fin n → Bool, (b ε)^2) = (2 ^ n : ℝ) * (∑ i : Fin n, (a i.succ)^2) :=
          ih (fun i => a i.succ)
        rw [hsum]
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Fin.sum_univ_succ, pow_succ]
        ring

theorem target_bound : RademacherHalfMassRadiusBound (1414213563/1000000000) := by
  let R : ℝ := 1414213563 / 1000000000
  have hR : (2 : ℝ) ≤ R^2 := by norm_num [R]
  refine ⟨by norm_num, ?_⟩
  intro n a ha
  let X (ε : Fin n → Bool) : ℝ := ∑ i, if ε i then a i else -(a i)
  let G := Finset.univ.filter (fun ε => |X ε| ≤ R)
  let B := Finset.univ.filter (fun ε => ¬ |X ε| ≤ R)
  have hB : 2 * (B.card : ℝ) ≤ (2 ^ n : ℝ) := calc
    _ = ∑ ε ∈ B, (2 : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ ε ∈ B, (X ε)^2 := by
      apply Finset.sum_le_sum
      intro ε hε
      have hr : R ≤ |X ε| := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hε).2)
      have hs := (sq_le_sq₀ (show 0 ≤ R by norm_num [R]) (abs_nonneg _)).mpr hr
      exact hR.trans (by simpa only [sq_abs] using hs)
    _ ≤ ∑ ε : Fin n → Bool, (X ε)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _ => sq_nonneg _)
    _ = _ * ∑ i : Fin n, (a i)^2 := sign_cube_second_moment n a
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)
  have hcard : G.card + B.card = 2 ^ n := by
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, G, B] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Bool))) (fun ε => |X ε| ≤ R))
  have hcard' : (G.card : ℝ) + (B.card : ℝ) = (2 ^ n : ℝ) := by exact_mod_cast hcard
  change (2 ^ n : ℝ) ≤ 2 * (G.card : ℝ)
  linarith only [hB, hcard']

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
