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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under kh/b50-khintchine-b4-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Khintchine `L^4` moment constant `B_4^4`:
    `2^(-n) ∑_ε (∑ ε_i a_i)^4 ≤ C · (∑ a_i²)^2` (exact double factorial `(4-1)!!`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (1 / (2 : ℝ) ^ n) *
      ∑ ε : Fin n → Bool, (∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * a i) ^ 4 ≤
      C * (∑ i : Fin n, (a i) ^ 2) ^ 2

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
private theorem signedTerm (a : ℝ) (b : Bool) :
    (if b then (1:ℝ) else -1)*a = if b then a else -a := by
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul]

theorem target_bound : target_pred (3) := by
  intro n a
  simpa only [signMoment,signedTotal,signedTerm] using momentFourBound a

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
