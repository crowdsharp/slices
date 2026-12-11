import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under kh/b50-khintchine-b8-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Khintchine `L^8` moment constant `B_8^8`:
    `2^(-n) ∑_ε (∑ ε_i a_i)^8 ≤ C · (∑ a_i²)^4` (exact double factorial `(8-1)!!`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (1 / (2 : ℝ) ^ n) *
      ∑ ε : Fin n → Bool, (∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * a i) ^ 8 ≤
      C * (∑ i : Fin n, (a i) ^ 2) ^ 4

private def signedTotal {n : ℕ} (a : Fin n → ℝ) (e : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if e i then a i else -(a i)

private noncomputable def signMoment {n : ℕ} (a : Fin n → ℝ) (k : ℕ) : ℝ :=
  (1 / (2 : ℝ)^n) * ∑ e : Fin n → Bool, (signedTotal a e)^k

private def tailWeights {n : ℕ} (a : Fin (n+1) → ℝ) : Fin n → ℝ := fun i => a i.succ

private theorem splitMoment {n : ℕ} (a : Fin (n+1) → ℝ) (k : ℕ) :
    signMoment a k = (1/(2:ℝ)^n) * ∑ e : Fin n → Bool,
      ((a 0 + signedTotal (tailWeights a) e)^k +
        (-(a 0) + signedTotal (tailWeights a) e)^k) / 2 := by
  unfold signMoment
  have hp : (∑ e : Fin (n+1) → Bool, (signedTotal a e)^k) =
      ∑ p : Bool × (Fin n → Bool),
        ((if p.1 then a 0 else -(a 0)) + signedTotal (tailWeights a) p.2)^k := by
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm _ _ ?_
    intro e
    simp only [signedTotal, Fin.sum_univ_succ, tailWeights, Fin.consEquiv]
    rfl
  rw [hp, Fintype.sum_prod_type_right]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false,
    div_eq_mul_inv, ← Finset.sum_mul, pow_succ]
  ring

private theorem sumConstCube {n : ℕ} (x : ℝ) :
    (∑ _ : Fin n → Bool, x) = (2:ℝ)^n * x := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

private theorem momentTwoStep {n : ℕ} (a : Fin (n+1) → ℝ) :
    signMoment a 2 = signMoment (tailWeights a) 2 + (a 0)^2 := by
  rw [splitMoment]
  have poly (x y : ℝ) : ((x+y)^2+(-x+y)^2)/2 = y^2 + x^2 := by ring
  simp only [poly,Finset.sum_add_distrib,sumConstCube,signMoment]
  field_simp

private theorem momentFourStep {n : ℕ} (a : Fin (n+1) → ℝ) :
    signMoment a 4 = signMoment (tailWeights a) 4 +
      (6*(a 0)^2)*signMoment (tailWeights a) 2 + (a 0)^4 := by
  rw [splitMoment]
  have poly (x y : ℝ) : ((x+y)^4+(-x+y)^4)/2 = y^4 + (6*x^2)*y^2 + x^4 := by ring
  simp only [poly,Finset.sum_add_distrib,sumConstCube,← Finset.mul_sum,signMoment]
  field_simp

private theorem momentSixStep {n : ℕ} (a : Fin (n+1) → ℝ) :
    signMoment a 6 = signMoment (tailWeights a) 6 +
      (15*(a 0)^2)*signMoment (tailWeights a) 4 +
      (15*(a 0)^4)*signMoment (tailWeights a) 2 + (a 0)^6 := by
  rw [splitMoment]
  have poly (x y : ℝ) : ((x+y)^6+(-x+y)^6)/2 =
      y^6 + (15*x^2)*y^4 + (15*x^4)*y^2 + x^6 := by ring
  simp only [poly,Finset.sum_add_distrib,sumConstCube,← Finset.mul_sum,signMoment]
  field_simp

private theorem momentEightStep {n : ℕ} (a : Fin (n+1) → ℝ) :
    signMoment a 8 = signMoment (tailWeights a) 8 +
      (28*(a 0)^2)*signMoment (tailWeights a) 6 +
      (70*(a 0)^4)*signMoment (tailWeights a) 4 +
      (28*(a 0)^6)*signMoment (tailWeights a) 2 + (a 0)^8 := by
  rw [splitMoment]
  have poly (x y : ℝ) : ((x+y)^8+(-x+y)^8)/2 =
      y^8 + (28*x^2)*y^6 + (70*x^4)*y^4 + (28*x^6)*y^2 + x^8 := by ring
  simp only [poly,Finset.sum_add_distrib,sumConstCube,← Finset.mul_sum,signMoment]
  field_simp

private theorem momentTwo {n : ℕ} (a : Fin n → ℝ) :
    signMoment a 2 = ∑ i : Fin n, (a i)^2 := by
  induction n with
  | zero => simp only [signMoment,signedTotal,Fin.sum_univ_zero,zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero,mul_zero]
  | succ n ih => rw [momentTwoStep,ih,Fin.sum_univ_succ,add_comm]; rfl

private theorem momentFour {n : ℕ} (a : Fin n → ℝ) :
    signMoment a 4 = 3*(∑ i : Fin n, (a i)^2)^2 - 2*∑ i : Fin n, (a i)^4 := by
  induction n with
  | zero => simp only [signMoment,signedTotal,Fin.sum_univ_zero,zero_pow (by decide : 4 ≠ 0),
      zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero,sub_self]
  | succ n ih =>
    rw [momentFourStep,ih,momentTwo,Fin.sum_univ_succ (fun i => (a i)^2),
      Fin.sum_univ_succ (fun i => (a i)^4)]
    unfold tailWeights
    ring

private theorem momentFourBound {n : ℕ} (a : Fin n → ℝ) :
    signMoment a 4 ≤ 3*(∑ i : Fin n, (a i)^2)^2 := by
  rw [momentFour]
  apply sub_le_self
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    pow_nonneg (sq_nonneg (a i)) 2 |>.trans_eq (by ring))

private theorem momentSixBound {n : ℕ} (a : Fin n → ℝ) :
    signMoment a 6 ≤ 15*(∑ i : Fin n, (a i)^2)^3 := by
  induction n with
  | zero => simp only [signMoment,signedTotal,Fin.sum_univ_zero,zero_pow (by decide : 6 ≠ 0),
      zero_pow (by decide : 3 ≠ 0),Finset.sum_const_zero,mul_zero,le_refl]
  | succ n ih =>
    let S := ∑ i : Fin n, (a i.succ)^2
    let x := (a 0)^2
    have hx : 0 ≤ x := sq_nonneg _
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [momentSixStep, momentTwo, Fin.sum_univ_succ]
    calc
      _ ≤ 15*S^3 + (15*x)*(3*S^2) + (15*x^2)*S + x^3 := by
        have e4 : a 0 ^ 4 = x^2 := by dsimp only [x]; ring
        have e6 : a 0 ^ 6 = x^3 := by dsimp only [x]; ring
        rw [e4,e6]
        exact add_le_add_left (add_le_add_left
          (add_le_add (ih _) (mul_le_mul_of_nonneg_left (momentFourBound _) (mul_nonneg (by norm_num : (0:ℝ) ≤ 15) hx))) _) _
      _ ≤ 15*(x+S)^3 := by
        nlinarith only [mul_nonneg (sq_nonneg x) hS, pow_nonneg hx 3]

private theorem momentEightBound {n : ℕ} (a : Fin n → ℝ) :
    signMoment a 8 ≤ 105*(∑ i : Fin n, (a i)^2)^4 := by
  induction n with
  | zero => simp only [signMoment,signedTotal,Fin.sum_univ_zero,zero_pow (by decide : 8 ≠ 0),
      zero_pow (by decide : 4 ≠ 0),Finset.sum_const_zero,mul_zero,le_refl]
  | succ n ih =>
    let S := ∑ i : Fin n, (a i.succ)^2
    let x := (a 0)^2
    have hx : 0 ≤ x := sq_nonneg _
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [momentEightStep,momentTwo,Fin.sum_univ_succ]
    calc
      _ ≤ 105*S^4 + (28*x)*(15*S^3) + (70*x^2)*(3*S^2) + (28*x^3)*S + x^4 := by
        have e4 : a 0 ^ 4 = x^2 := by dsimp only [x]; ring
        have e6 : a 0 ^ 6 = x^3 := by dsimp only [x]; ring
        have e8 : a 0 ^ 8 = x^4 := by dsimp only [x]; ring
        rw [e4,e6,e8]
        exact add_le_add_left (add_le_add_left (add_le_add
          (add_le_add (ih _) (mul_le_mul_of_nonneg_left (momentSixBound _) (mul_nonneg (by norm_num : (0:ℝ) ≤ 28) hx)))
          (mul_le_mul_of_nonneg_left (momentFourBound _) (mul_nonneg (by norm_num : (0:ℝ) ≤ 70) (sq_nonneg x)))) _) _
      _ ≤ 105*(x+S)^4 := by
        nlinarith only [mul_nonneg (sq_nonneg x) (sq_nonneg S),
          mul_nonneg (pow_nonneg hx 3) hS,pow_nonneg hx 4]
private theorem signedTerm (a : ℝ) (b : Bool) :
    (if b then (1:ℝ) else -1)*a = if b then a else -a := by
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul]

theorem target_bound : target_pred (105) := by
  intro n a
  simpa only [signMoment,signedTotal,signedTerm] using momentEightBound a

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
