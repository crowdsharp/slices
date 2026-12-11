import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (M : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b47-code-a-5-3-upper/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: upper bound `A(5, 3) ≤ M` for every binary code
    `C ⊆ (Fin 5 → Bool)` of minimum Hamming distance `≥ 3`. -/
def target_pred (M : ℝ) : Prop :=
  ∀ C : Finset (Fin 5 → Bool),
    (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      3 ≤ (Finset.univ.filter (fun i : Fin 5 => u i ≠ v i)).card) →
    (C.card : ℝ) ≤ M

/-- Plotkin Bound for Binary Codes (2d > n): |C| ≤ 2d / (2d − n) -/
noncomputable def lemma_plotkin_bound_spec : Prop :=
  ∀ (n d : ℕ) (C : Finset (Fin n → Bool)),
    n < 2 * d →
    (∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card) →
    C.card * (2 * d - n) ≤ 2 * d

private def Hamming {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ v i)).card

private def character (b : Bool) : ℤ := if b then -1 else 1

private theorem pair_moment {n : ℕ} (u v : Fin n → Bool) :
    (n : ℤ) - 2 * (Hamming u v : ℤ) = ∑ i : Fin n, character (u i) * character (v i) := by
  have h (i : Fin n) : character (u i) * character (v i) =
      1 - 2 * (if u i ≠ v i then 1 else 0) := by
    cases u i <;> cases v i <;> decide
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Hamming]

private theorem square_moment {n : ℕ} (Code : Finset (Fin n → Bool)) :
    (∑ u ∈ Code, ∑ v ∈ Code, ((n : ℤ) - 2 * (Hamming u v : ℤ))) =
      ∑ i : Fin n, (∑ u ∈ Code, character (u i)) ^ 2 := by
  simp only [pair_moment]
  calc
    _ = ∑ u ∈ Code, ∑ i : Fin n, ∑ v ∈ Code, character (u i) * character (v i) := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ i : Fin n, ∑ u ∈ Code, ∑ v ∈ Code, character (u i) * character (v i) :=
      Finset.sum_comm
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]

private theorem packing_bound : lemma_plotkin_bound_spec := by
  classical
  intro n d C hn h
  let m := (2*d-n : ℕ)
  have hm : (m:ℤ) = 2*(d:ℤ) - n := by
    unfold m
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  have hnn : 0 ≤ (∑ u ∈ C, ∑ v ∈ C, ((n:ℤ)-2*(Hamming u v:ℤ))) := by
    rw [square_moment]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow (u : Fin n → Bool) (hu : u ∈ C) :
      (∑ v ∈ C, ((n:ℤ)-2*(Hamming u v:ℤ))) ≤ 2*(d:ℤ)-(C.card:ℤ)*(m:ℤ) := by
    calc
      _ ≤ ∑ v ∈ C, ((if v=u then 2*(d:ℤ) else 0)-(m:ℤ)) := by
        apply Finset.sum_le_sum
        intro v hv
        split
        · rename_i e
          subst v
          simp only [Hamming,ne_self_iff_false,Finset.filter_false,Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero,hm]
          omega
        · rename_i he
          have hd := h u hu v hv (Ne.symm he)
          change d ≤ Hamming u v at hd
          omega
      _ = _ := by simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',hu,ite_true,
        Finset.sum_const,nsmul_eq_mul]
  have ht := hnn.trans (Finset.sum_le_sum hrow)
  rw [Finset.sum_const,nsmul_eq_mul] at ht
  by_cases hc : C.card=0
  · simp only [hc,zero_mul,Nat.zero_le]
  · have hp : (0:ℤ) < C.card := by omega
    have hb := nonneg_of_mul_nonneg_right ht hp
    have hi : (C.card:ℤ)*(m:ℤ) ≤ 2*(d:ℤ) := by linarith only [hb]
    exact_mod_cast hi


private def ones {n : ℕ} (u : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => u i = true)).card

private def parity {n : ℕ} (u : Fin n → Bool) : Bool := decide (ones u % 2=1)

private theorem parity_value {n : ℕ} (u : Fin n → Bool) :
    (if parity u then 1 else 0 : ℕ) = ones u % 2 := by
  unfold parity
  by_cases h : ones u % 2=1
  · simp only [h,decide_true,ite_true]
  · simp only [decide_eq_false h,Bool.false_eq_true,ite_false]
    omega

private theorem parity_sum {n : ℕ} (u v : Fin n → Bool) :
    ones u+ones v = Hamming u v + 2*(Finset.univ.filter (fun i => u i=true ∧ v i=true)).card := by
  simp only [ones,Hamming,Finset.card_filter,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases u i <;> cases v i <;> decide

private def extend (u : Fin 5 → Bool) : Fin 6 → Bool := Fin.cons (parity u) u

private theorem extend_distance (u v : Fin 5 → Bool) (h : 3 ≤ Hamming u v) :
    4 ≤ Hamming (extend u) (extend v) := by
  have hd : Hamming (extend u) (extend v) =
      (if parity u≠parity v then 1 else 0)+Hamming u v := by
    change (Finset.univ.filter (fun i : Fin 6 => extend u i ≠ extend v i)).card =
      (if parity u≠parity v then 1 else 0)+Hamming u v
    rw [Fin.card_filter_univ_succ']
    simp only [extend,Fin.cons_zero,Fin.cons_succ,Hamming]
  rw [hd]
  by_cases he : parity u=parity v
  · have hp := congrArg (fun b => if b then (1:ℕ) else 0) he
    rw [parity_value,parity_value] at hp
    simp only [he,ne_self_iff_false,ite_false,zero_add]
    have hs := parity_sum u v
    omega
  · rw [if_pos he]
    omega

theorem target_bound : target_pred (4) := by
  classical
  intro C h
  have hinj : Function.Injective extend := by
    intro u v he
    exact congrArg Fin.tail he
  have hb := packing_bound 6 4 (C.image extend) (by decide) (by
    intro u hu v hv hn
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact extend_distance a b (h a ha b hb (fun he => hn (congrArg extend he))))
  rw [Finset.card_image_of_injective _ hinj] at hb
  exact_mod_cast (show C.card ≤ 4 by omega)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
