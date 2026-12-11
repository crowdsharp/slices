/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-hamming-singleton-plotkin-coding`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-hamming-singleton-plotkin-coding/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Singleton Coordinate-Projection & Plotkin Large-Distance Binary Code Bounds (`summit-hamming-singleton-plotkin-coding`):
    Decomposed into Singleton prefix-puncturing injectivity (M ≤ 2^{n−d+1}) + Plotkin coordinatewise variance double-counting (M(2d − n) ≤ 2d for 2d > n).
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-hamming-singleton-plotkin-coding/`. -/
def target_conjecture : Prop :=
  (∀ (n M d : ℕ) (code : Fin M → Fin n → Bool),
    1 ≤ d → d ≤ n →
    (∀ i j : Fin M, i ≠ j →
      d ≤ ((Finset.univ.filter (fun k : Fin n => code i k ≠ code j k)).card)) →
    M ≤ 2 ^ (n - (d - 1))) ∧
  (∀ (n M d : ℕ) (code : Fin M → Fin n → Bool),
    n < 2 * d →
    (∀ i j : Fin M, i ≠ j →
      d ≤ ((Finset.univ.filter (fun k : Fin n => code i k ≠ code j k)).card)) →
    M * (2 * d - n) ≤ 2 * d)

/- Reuses the CrowdSharp Singleton and Plotkin proofs by ChubbyChaCha. -/
private def lemma_singleton_puncturing_injectivity_spec : Prop :=
  ∀ (n M d : ℕ) (code : Fin M → Fin n → Bool),
    1 ≤ d → d ≤ n →
    (∀ i j : Fin M, i ≠ j →
      d ≤ ((Finset.univ.filter (fun k : Fin n => code i k ≠ code j k)).card)) →
    M ≤ 2 ^ (n - (d - 1))

private theorem singletonBound : lemma_singleton_puncturing_injectivity_spec := by
  intro n M d code hd hdn hdist
  classical
  let L := n-(d-1)
  have hL : L ≤ n := Nat.sub_le _ _
  let f (i : Fin M) (j : Fin L) := code i ⟨j.val,j.isLt.trans_le hL⟩
  have inj : Function.Injective f := by
    intro i j h
    by_contra hij
    have hs := hdist i j hij
    have hb := Finset.card_le_card_of_injOn (s:=Finset.univ.filter (fun k : Fin n => code i k ≠ code j k))
      (t:=Finset.Ico L n) Fin.val (fun k hk => by
        refine Finset.mem_Ico.mpr ⟨?_,k.isLt⟩
        by_contra! hl
        exact (Finset.mem_filter.mp hk).2 (congrFun h (⟨k.val,hl⟩ : Fin L))) (fun _ _ _ _ e => Fin.ext e)
    rw [Nat.card_Ico] at hb
    have hdif := hs.trans hb
    dsimp [L] at hdif
    omega
  simpa [L,Fintype.card_fun] using Fintype.card_le_of_injective f inj

private def PlotkinLargeDistanceCodeFactorBound (C : ℝ) : Prop :=
  ∀ (n M d : ℕ) (code : Fin M → Fin n → Bool),
    n < 2 * d →
    (∀ i j : Fin M, i ≠ j →
      d ≤ ((Finset.univ.filter (fun k : Fin n => code i k ≠ code j k)).card)) →
    (M : ℝ) * (2 * (d : ℝ) - (n : ℝ)) ≤ C * (d : ℝ)



/-- Plotkin Ordered-Pair Hamming Distance Double-Counting Bound (∑_{i,j} d_H(c_i, c_j) ≤ n M² / 2) (`lemma-plotkin-double-counting-sum`): Swaps summation to coordinates k ∈ Fin n and applies 4 a_k (M − a_k) ≤ M² to upper-bound the total pairwise Hamming distance sum. -/
def lemma_plotkin_double_counting_sum_spec : Prop :=
  ∀ (n M : ℕ) (code : Fin M → Fin n → Bool),
    2 * (∑ i : Fin M, ∑ j : Fin M,
      ((Finset.univ.filter (fun k : Fin n => code i k ≠ code j k)).card)) ≤ n * (M ^ 2)

private theorem structural : lemma_plotkin_double_counting_sum_spec := by
  intro n M code
  classical
  let diff (i j : Fin M) (k : Fin n) : ℕ := if code i k ≠ code j k then 1 else 0
  have dcard (i j : Fin M) : (Finset.univ.filter (fun k => code i k ≠ code j k)).card = ∑ k,diff i j k := by
    exact (Finset.sum_boole (R:=ℕ) (fun k : Fin n => code i k ≠ code j k) Finset.univ).symm
  have col (k : Fin n) : 2*(∑ i,∑ j,diff i j k) ≤ M^2 := by
    let t := (Finset.univ.filter (fun i : Fin M => code i k=true)).card
    let f := (Finset.univ.filter (fun i : Fin M => code i k=false)).card
    have ht : t+f=M := by
      have he := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun i : Fin M => code i k=true)
      simpa [t,f] using he
    have rows (i : Fin M) : ∑ j,diff i j k = if code i k then f else t := by
      cases hi : code i k <;> simp only [diff,hi,Finset.sum_boole,Bool.false_eq_true,ite_false,ite_true] <;>
        apply congrArg Finset.card <;> ext j <;> cases hj : code j k <;> simp [hj]
    have total : (∑ i,∑ j,diff i j k) = t*f + f*t := by
      simp_rw [rows]
      rw [Finset.sum_ite]
      simp [t,f]
    rw [total,← ht]
    have hsq := sq_nonneg ((t:ℤ)-f)
    zify
    nlinarith
  simp_rw [dcard]
  have hs : (∑ i,∑ j,∑ k,diff i j k) = ∑ k,∑ i,∑ j,diff i j k := by
    calc
      _ = ∑ i,∑ k,∑ j,diff i j k := Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [hs,Finset.mul_sum]
  exact (Finset.sum_le_sum (fun k _ => col k)).trans_eq (by simp)


private theorem plotkinBound : PlotkinLargeDistanceCodeFactorBound (2) := by
  intro n M d code hn hdist
  classical
  by_cases hz : M=0
  · simp [hz]
  have hM : (0:ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hz
  let D (i j : Fin M) := (Finset.univ.filter (fun k => code i k ≠ code j k)).card
  have row (i : Fin M) : (M-1)*d ≤ ∑ j,D i j := by
    let s := (Finset.univ : Finset (Fin M)).erase i
    calc
      _ = ∑ j ∈ s,d := by simp [s,Finset.card_erase_of_mem]
      _ ≤ ∑ j ∈ s,D i j := Finset.sum_le_sum (fun j hj => hdist i j (Finset.mem_erase.mp hj).1.symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hlow := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hlow
  have hraw := (Nat.mul_le_mul_left 2 hlow).trans (structural n M code)
  have hr : 2*((M:ℝ)*(((M:ℝ)-1)*d)) ≤ n*(M:ℝ)^2 := by
    have hh := (Nat.cast_le (α:=ℝ)).2 hraw
    simpa only [Nat.cast_id,Nat.cast_mul,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hz),Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow] using hh
  apply le_of_mul_le_mul_left (a:= (M:ℝ))
  · nlinarith only [hr]
  · exact hM



theorem target_theorem : target_conjecture := by
  constructor
  · exact singletonBound
  · intro n M d code hnd hdist
    have h := plotkinBound n M d code hnd hdist
    have h' : ((M * (2*d-n) : ℕ) : ℝ) ≤ ((2*d : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hnd.le]
      exact h
    exact_mod_cast h'

#print axioms target_theorem

end SharpBounds
