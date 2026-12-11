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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b47-code-a-12-6-upper/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: upper bound `A(12, 6) ≤ M` for every binary code
    `C ⊆ (Fin 12 → Bool)` of minimum Hamming distance `≥ 6`. -/
def target_pred (M : ℝ) : Prop :=
  ∀ C : Finset (Fin 12 → Bool),
    (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      6 ≤ (Finset.univ.filter (fun i : Fin 12 => u i ≠ v i)).card) →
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


private def puncture (u : Fin 12 → Bool) : Fin 11 → Bool := Fin.tail u

private theorem puncture_dist {u v : Fin 12 → Bool} (h : u 0 = v 0) :
    Hamming (puncture u) (puncture v) = Hamming u v := by
  unfold Hamming
  rw [Fin.card_filter_univ_succ' (n:=11)]
  simp only [h,ne_self_iff_false,ite_false,zero_add,puncture,Fin.tail_def]
  rfl

private theorem fiber_bound (C : Finset (Fin 12 → Bool))
    (h : ∀ u ∈ C, ∀ v ∈ C, u≠v → 6 ≤ Hamming u v)
    (p : Bool → Prop) [DecidablePred p] (hp : ∀ a b,p a → p b → a=b) :
    (C.filter (fun u => p (u 0))).card ≤ 12 := by
  classical
  let F := C.filter (fun u => p (u 0))
  have hf : Set.InjOn puncture (F : Set (Fin 12 → Bool)) := by
    intro u hu v hv he
    funext i
    refine Fin.cases ?_ (fun j => congrFun he j) i
    exact hp _ _ (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hb := packing_bound 11 6 (F.image puncture) (by decide) (by
    intro a ha b hb hne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨huC,hu0⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvC,hv0⟩ := Finset.mem_filter.mp hv
    change 6 ≤ Hamming (puncture u) (puncture v)
    rw [puncture_dist (hp _ _ hu0 hv0)]
    exact h u huC v hvC (fun he => hne (congrArg puncture he)))
  rw [Finset.card_image_of_injOn hf] at hb
  change F.card ≤ 12
  omega

theorem target_bound : target_pred (24) := by
  intro C h
  have hfalse := fiber_bound C h (fun b => b=false) (by intro a b ha hb; exact ha.trans hb.symm)
  have htrue := fiber_bound C h (fun b => ¬ b=false) (by decide)
  have hsum := Finset.card_filter_add_card_filter_not (s := C) (p := fun u => u 0 = false)
  exact_mod_cast (show C.card ≤ 24 by omega)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
