import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Bernstein–Hart Hypercube Subcube Average Internal Degree Factor (|E(A, A)| / |A| ≤ C · k for |A| ≤ 2^k) (`hypercube-subcube-internal-degree-cap`):
    Exact sharp constant C = 1 in sum_{x in A} deg_A(x) <= C * k * |A| for |A| <= 2^k. -/
def HypercubeSubcubeInternalDegreeCapBound (C : ℝ) : Prop :=
  ∀ (d k : ℕ) (A : Finset (Fin d → Bool)),
    A.card ≤ 2 ^ k →
    (((A.product A).filter (fun p =>
      (Finset.univ.filter (fun i : Fin d => p.1 i ≠ p.2 i)).card = 1)).card : ℝ) ≤
      C * (k : ℝ) * (A.card : ℝ)

end SharpBounds

namespace SharpBounds
private abbrev Cube (d : ℕ) := Fin d → Bool
private def hd {d : ℕ} (x y : Cube d) :=
  (Finset.univ.filter fun i => x i ≠ y i).card
private def slice {d : ℕ} (A : Finset (Cube (d+1))) (t : Bool) : Finset (Cube d) :=
  Finset.univ.filter fun x => Fin.cons t x ∈ A

private theorem sumCube {d : ℕ} (f : Cube (d+1) → ℕ) :
    (∑ x, f x) = (∑ x : Cube d, f (Fin.cons false x)) + ∑ x : Cube d, f (Fin.cons true x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv_apply]
  exact Nat.add_comm _ _

private theorem sliceCard {d : ℕ} (A : Finset (Cube (d+1))) :
    A.card = (slice A false).card + (slice A true).card := by
  have h := sumCube (fun x => if x ∈ A then 1 else 0)
  simpa [slice,Finset.sum_boole] using h

private theorem hdCons {d : ℕ} (s t : Bool) (x y : Cube d) :
    hd (Fin.cons s x) (Fin.cons t y) = (if s=t then 0 else 1) + hd x y := by
  have h := Fin.sum_univ_succ (fun i : Fin (d+1) =>
    if Fin.cons (α := fun _ => Bool) s x i ≠ Fin.cons (α := fun _ => Bool) t y i then (1:ℕ) else 0)
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_boole, Nat.cast_id] at h
  simpa only [hd,ite_not] using h
private def edges {d : ℕ} (A : Finset (Cube d)) :=
  ((A.product A).filter fun p => hd p.1 p.2 = 1).card
private def flag {d : ℕ} (A : Finset (Cube d)) (x y : Cube d) : ℕ :=
  if x ∈ A ∧ y ∈ A ∧ hd x y = 1 then 1 else 0

private theorem edgesSum {d : ℕ} (A : Finset (Cube d)) :
    edges A = ∑ x, ∑ y, flag A x y := by
  classical
  have h : (A.product A).filter (fun p => hd p.1 p.2 = 1) =
      Finset.univ.filter (fun p : Cube d × Cube d => p.1 ∈ A ∧ p.2 ∈ A ∧ hd p.1 p.2 = 1) := by
    ext ⟨x,y⟩
    simp [and_assoc]
  unfold edges
  rw [h]
  have hsum := Finset.sum_boole (R := ℕ)
    (fun p : Cube d × Cube d => p.1 ∈ A ∧ p.2 ∈ A ∧ hd p.1 p.2 = 1) Finset.univ
  rw [Fintype.sum_prod_type] at hsum
  exact hsum.symm

private theorem hdZero {d : ℕ} (x y : Cube d) : hd x y = 0 ↔ x=y := by
  classical
  constructor
  · intro h
    have empty := Finset.card_eq_zero.mp h
    funext i
    by_contra hn
    have hi : i ∈ Finset.univ.filter (fun j => x j ≠ y j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    rw [empty] at hi
    simpa using hi
  · rintro rfl; simp [hd]

private theorem blockSame {d : ℕ} (A : Finset (Cube (d+1))) (s : Bool) :
    (∑ x : Cube d, ∑ y : Cube d, flag A (Fin.cons s x) (Fin.cons s y)) = edges (slice A s) := by
  rw [edgesSum]
  simp [flag,hdCons,slice]

private theorem blockOpp {d : ℕ} (A : Finset (Cube (d+1))) (s t : Bool) (hst : s≠t) :
    (∑ x : Cube d, ∑ y : Cube d, flag A (Fin.cons s x) (Fin.cons t y)) =
      ((slice A s) ∩ (slice A t)).card := by
  classical
  have each (x : Cube d) : (∑ y : Cube d, flag A (Fin.cons s x) (Fin.cons t y)) =
      if x ∈ slice A s ∩ slice A t then 1 else 0 := by
    have e (y : Cube d) : flag A (Fin.cons s x) (Fin.cons t y) =
        if y = x then (if x ∈ slice A s ∩ slice A t then 1 else 0) else 0 := by
      by_cases he : y=x
      · subst y
        simp [flag,hdCons,hst,hdZero,slice]
      · simp [flag,hdCons,hst,hdZero,he,Ne.symm he]
    simp_rw [e]
    simp
  simp_rw [each]
  simp only [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext x
  simp

private theorem splitEdges {d : ℕ} (A : Finset (Cube (d+1))) :
    edges A ≤ edges (slice A false) + edges (slice A true) +
      2 * min (slice A false).card (slice A true).card := by
  let S := slice A false
  let T := slice A true
  have h : (S ∩ T).card ≤ min S.card T.card :=
    le_min (Finset.card_le_card Finset.inter_subset_left) (Finset.card_le_card Finset.inter_subset_right)
  rw [edgesSum,sumCube]
  simp_rw [sumCube (d := d) (fun y => flag A _ y)]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,blockSame,blockSame,
    blockOpp _ false true (by decide),blockOpp _ true false (by decide),Finset.inter_comm (slice A true)]
  change _ + _ + (_ + _) ≤ _ + _ + 2 * min S.card T.card
  dsimp only [S,T] at *
  omega

private theorem halfEntropy {p : ℝ} (hp : 0 ≤ p) (hh : p ≤ 1/2) :
    2*p*Real.log 2 ≤ Real.binEntropy p := by
  have h := Real.strictConcave_binEntropy.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (2:ℝ)⁻¹ ∈ Set.Icc 0 1 by norm_num)
    (show 0 ≤ 1-2*p by linarith) (show 0 ≤ 2*p by linarith)
    (show 1-2*p+2*p=1 by ring)
  simp only [smul_eq_mul,Real.binEntropy_zero,Real.binEntropy_two_inv,mul_zero,zero_add] at h
  convert h using 1 <;> congr 1 <;> ring

private theorem energyJoinOrdered {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a*Real.log a + b*Real.log b + 2*a*Real.log 2 ≤ (a+b)*Real.log (a+b) := by
  rcases ha.eq_or_lt with h | ha
  · simp [← h]
  have hb := ha.trans_le hab
  have hs := add_pos ha hb
  have hp : 1-a/(a+b)=b/(a+b) := by field_simp; ring
  have ident : (a+b)*Real.binEntropy (a/(a+b)) =
      (a+b)*Real.log (a+b) - a*Real.log a - b*Real.log b := by
    rw [Real.binEntropy,hp,Real.log_inv,Real.log_inv,Real.log_div ha.ne' hs.ne',Real.log_div hb.ne' hs.ne']
    field_simp
    <;> ring
  have half := halfEntropy (div_nonneg ha.le hs.le) (show a/(a+b) ≤ 1/2 from
    (div_le_iff₀ hs).mpr (by linarith))
  have hl := mul_le_mul_of_nonneg_left half hs.le
  rw [ident] at hl
  have he : (a+b)*(2*(a/(a+b))*Real.log 2) = 2*a*Real.log 2 := by field_simp
  rw [he] at hl
  linarith

private theorem energyJoin (a b : ℕ) :
    (a:ℝ)*Real.log a + (b:ℝ)*Real.log b + 2*(min a b:ℕ)*Real.log 2 ≤
      ((a:ℝ)+b)*Real.log (a+b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact energyJoinOrdered (by positivity) (by exact_mod_cast h)
  · rw [min_eq_right h]
    simpa [add_comm,add_left_comm,add_assoc] using
      (energyJoinOrdered (a := (b:ℝ)) (b := (a:ℝ)) (by positivity) (by exact_mod_cast h))

private theorem energy {d : ℕ} (A : Finset (Cube d)) :
    (edges A : ℝ)*Real.log 2 ≤ (A.card:ℝ)*Real.log A.card := by
  induction d with
  | zero =>
    have z : edges A = 0 := by simp [edges,hd]
    rw [z,Nat.cast_zero,zero_mul]
    by_cases ha : A.card=0
    · simp [ha]
    · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ A.card by omega)))
  | succ d ih =>
    let S := slice A false
    let T := slice A true
    have e : (edges A : ℝ) ≤ edges S + edges T + 2*(min S.card T.card : ℕ) := by exact_mod_cast splitEdges A
    have hp := mul_le_mul_of_nonneg_right e (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    have hj := energyJoin S.card T.card
    have sc : (A.card : ℝ) = S.card + T.card := by exact_mod_cast sliceCard A
    rw [sc]
    nlinarith only [hp,ih S,ih T,hj]

private theorem cubeEdgeCap {d k : ℕ} (A : Finset (Cube d)) (hc : A.card ≤ 2^k) :
    edges A ≤ k*A.card := by
  by_cases hz : A.card = 0
  · have h := Finset.card_eq_zero.mp hz
    simp [h,edges]
  have hl : Real.log (A.card:ℝ) ≤ k*Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hz)) (by exact_mod_cast hc)
  have e := energy A
  have hu := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) A.card)
  have hb : (edges A:ℝ)*Real.log 2 ≤ ((k:ℝ)*A.card)*Real.log 2 := by nlinarith only [e,hu]
  exact_mod_cast (le_of_mul_le_mul_right hb (Real.log_pos (by norm_num : (1:ℝ) < 2)))
theorem target_bound : HypercubeSubcubeInternalDegreeCapBound (1) := by
  intro d k A h
  rw [one_mul]
  exact_mod_cast cubeEdgeCap A h
end SharpBounds

#print axioms SharpBounds.target_bound
