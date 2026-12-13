import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Edge-Isoperimetric Inequality on the `5`-Cube `Q_5` at size `8`:
    every subset `S ⊆ (Fin 5 → Bool)` of size `8` has edge boundary `≥ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (Fin 5 → Bool),
    S.card = 8 →
    C ≤ ((Finset.univ.filter (fun p : (Fin 5 → Bool) × Fin 5 =>
      p.1 ∈ S ∧ Function.update p.1 p.2 (!p.1 p.2) ∉ S)).card : ℝ)

end SharpBounds

namespace SharpBounds

open scoped Classical

private noncomputable def internalEdges (n : ℕ) (S : Finset (Fin n → Bool)) : ℕ :=
  ∑ x : Fin n → Bool, ∑ i : Fin n,
    if x ∈ S ∧ Function.update x i (!x i) ∈ S then (1:ℕ) else 0

private noncomputable def cubeSlice {n : ℕ} (S : Finset (Fin (n+1) → Bool)) (b : Bool) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => Fin.cons b x ∈ S)

private theorem sumCubeSucc {n : ℕ} (f : (Fin (n+1) → Bool) → ℕ) :
    (∑ x, f x) = (∑ x, f (Fin.cons true x)) + (∑ x, f (Fin.cons false x)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f]
  simp only [Fintype.sum_prod_type,Fin.consEquiv_apply,Fintype.sum_bool]

private theorem sliceVolume {n : ℕ} (S : Finset (Fin (n+1) → Bool)) :
    (cubeSlice S true).card + (cubeSlice S false).card = S.card := by
  have h : (∑ x : Fin (n+1) → Bool, if x ∈ S then (1:ℕ) else 0) = S.card := by
    rw [Finset.sum_boole]
    simp
  rw [sumCubeSucc] at h
  simpa only [cubeSlice,Finset.sum_boole,Nat.cast_id] using h

private theorem internalSucc {n : ℕ} (S : Finset (Fin (n+1) → Bool)) :
    internalEdges (n+1) S =
      internalEdges n (cubeSlice S true) + internalEdges n (cubeSlice S false)
        + 2 * (cubeSlice S true ∩ cubeSlice S false).card := by
  unfold internalEdges
  rw [sumCubeSucc]
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.update_cons_zero,
    ← Fin.cons_update, Bool.not_true, Bool.not_false, Finset.sum_add_distrib]
  have hr : (∑ x : Fin n → Bool, if Fin.cons true x ∈ S ∧ Fin.cons false x ∈ S then (1:ℕ) else 0) =
      (cubeSlice S true ∩ cubeSlice S false).card := by
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    apply congrArg Finset.card
    ext x
    simp [cubeSlice]
  have hs : (∑ x : Fin n → Bool, if Fin.cons false x ∈ S ∧ Fin.cons true x ∈ S then (1:ℕ) else 0) =
      (cubeSlice S true ∩ cubeSlice S false).card := by
    simpa only [and_comm] using hr
  rw [hr,hs]
  simp only [cubeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

private def capacity : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 4
  | 4 => 8
  | 5 => 10
  | 6 => 14
  | 7 => 18
  | _ => 24

private theorem capacitySplit (a b : ℕ) (h : a+b ≤ 8) :
    capacity a + capacity b + 2 * min a b ≤ capacity (a+b) := by
  have ha : a≤8 := by omega
  have hb : b≤8 := by omega
  interval_cases a <;> interval_cases b <;> norm_num [capacity] at *

private theorem internalCapacity (n : ℕ) (S : Finset (Fin n → Bool)) (h : S.card≤8) :
    internalEdges n S ≤ capacity S.card := by
  induction n with
  | zero => simp [internalEdges]
  | succ n ih =>
    let U := cubeSlice S true
    let V := cubeSlice S false
    have hs : U.card+V.card=S.card := sliceVolume S
    have hu : U.card≤8 := by omega
    have hv : V.card≤8 := by omega
    have hc : (U∩V).card ≤ min U.card V.card :=
      le_min (Finset.card_le_card Finset.inter_subset_left)
        (Finset.card_le_card Finset.inter_subset_right)
    rw [internalSucc]
    change internalEdges n U + internalEdges n V + 2*(U∩V).card ≤ capacity S.card
    rw [← hs]
    exact (Nat.add_le_add (Nat.add_le_add (ih U hu) (ih V hv))
      (Nat.mul_le_mul_left 2 hc)).trans (capacitySplit _ _ (hs.trans_le h))

private theorem boundaryPlusInternal (n : ℕ) (S : Finset (Fin n → Bool)) :
    ((Finset.univ.filter (fun p : (Fin n → Bool) × Fin n =>
      p.1 ∈ S ∧ Function.update p.1 p.2 (!p.1 p.2) ∉ S)).card) + internalEdges n S =
      S.card*n := by
  have hcard := Finset.sum_boole (R:=ℕ) (fun p : (Fin n → Bool) × Fin n =>
    p.1 ∈ S ∧ Function.update p.1 p.2 (!p.1 p.2) ∉ S) Finset.univ
  simp only [Nat.cast_id] at hcard
  rw [← hcard, Fintype.sum_prod_type, internalEdges, ← Finset.sum_add_distrib]
  calc
    _ = ∑ x : Fin n → Bool, if x ∈ S then n else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ i : Fin n, if x ∈ S then (1:ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hx : x ∈ S <;> by_cases hy : Function.update x i (!x i) ∈ S <;> simp [hx,hy]
        _ = _ := by
          by_cases hx : x∈S <;> simp [hx]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

theorem target_bound : target_pred (16 : ℝ) := by
  intro S hS
  have hin := internalCapacity 5 S (hS.trans_le (by norm_num))
  have hsum := boundaryPlusInternal 5 S
  rw [hS] at hin hsum
  norm_num [capacity] at hin hsum
  have hnat : 16 ≤ ((Finset.univ.filter (fun p : (Fin 5 → Bool) × Fin 5 =>
    p.1 ∈ S ∧ Function.update p.1 p.2 (!p.1 p.2) ∉ S)).card) := by omega
  exact_mod_cast hnat

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
