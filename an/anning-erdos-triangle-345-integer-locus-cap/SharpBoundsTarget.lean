import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Int.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.AnningErdosTriangle345IntegerLocusCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : AnningErdosTriangle345IntegerLocusCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/an/anning-erdos-triangle-345-integer-locus-cap/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Anning–Erdős Non-Collinear Integer-Distance Finiteness Bound on the (3, 4, 5) Right Triangle (Max Points at Integer Distances From All 3 Corners ≤ C = 20) (`anning-erdos-triangle-345-integer-locus-cap`):
    Upper bound C on the number of planar points at integer distances from all three vertices of the (3, 4, 5) right triangle. -/
def AnningErdosTriangle345IntegerLocusCapBound (C : ℝ) : Prop :=
  4 ≤ C ∧
  ∃ S : Finset (Fin 2 → ℝ),
    (S.card : ℝ) ≤ C ∧
    ∀ p : Fin 2 → ℝ,
      (∃ a b c : ℕ,
        ((p 0) ^ 2) + ((p 1) ^ 2) = ((a : ℝ) ^ 2) ∧
        (((p 0 - 3) ^ 2) + ((p 1) ^ 2) = ((b : ℝ) ^ 2)) ∧
        (((p 0) ^ 2) + ((p 1 - 4) ^ 2) = ((c : ℝ) ^ 2))) →
      p ∈ S

private def coefA (u v : ℤ) : ℤ := 64*u^2 + 36*v^2 - 576
private def coefB (u v : ℤ) : ℤ := -64*u*(9-u^2) - 36*v*(16-v^2)
private def coefC (u v : ℤ) : ℤ := 16*(9-u^2)^2 + 9*(16-v^2)^2
private def disc (u v : ℤ) : ℤ := coefB u v ^ 2 - 4 * coefA u v * coefC u v
private def poly (u v a : ℤ) : ℤ := coefA u v * a^2 + coefB u v * a + coefC u v
private def numX (u a : ℤ) : ℤ := 9-2*a*u-u^2
private def numY (v a : ℤ) : ℤ := 16-2*a*v-v^2
private def scaledPoints : Finset (ℤ × ℤ) := {(18,0),(18,32),(0,32),(0,-32),(-18,0),(0,0)}
private def coordinateList : List (Fin 2 → ℝ) :=
  [![3,0],![3,4],![0,4],![0,-4],![-3,0],![0,0]]

private theorem degenerateChecked : ∀ i : Fin 7, ∀ j : Fin 9,
    let u := (i.val : ℤ)-3; let v := (j.val : ℤ)-4
    coefA u v = 0 → coefB u v = 0 ∧ coefC u v ≠ 0 := by decide

private def sqrtTable : Fin 7 → Fin 9 → ℕ :=
  ![![0,0,0,0,0,0,0,0,0],
    ![0,1391,1859,2036,1967,1662,1115,0,0],
    ![0,1646,2304,2629,2660,2409,1881,1077,0],
    ![0,1523,2285,2732,2880,2732,2285,1523,0],
    ![0,1077,1881,2409,2660,2629,2304,1646,0],
    ![0,0,1115,1662,1967,2036,1859,1391,0],
    ![0,0,0,0,0,0,0,0,0]]

private theorem sqrtChecked : ∀ i : Fin 7, ∀ j : Fin 9,
    let n := (disc ((i.val : ℤ)-3) ((j.val : ℤ)-4)).toNat
    sqrtTable i j ^ 2 ≤ n ∧ n < (sqrtTable i j + 1) ^ 2 := by decide

private noncomputable def fromNumerators (q : ℤ × ℤ) : Fin 2 → ℝ := ![(q.1 : ℝ)/6, (q.2 : ℝ)/8]

private theorem fromNumerators_mem (q : ℤ × ℤ) (hq : q ∈ scaledPoints) :
    fromNumerators q ∈ coordinateList := by
  simp only [scaledPoints, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [fromNumerators, coordinateList]

private theorem rootsChecked : ∀ i : Fin 7, ∀ j : Fin 9, ∀ sgn : Bool,
    let u := (i.val : ℤ)-3; let v := (j.val : ℤ)-4
    let s : ℤ := sqrtTable i j
    let a := ((if sgn then s else -s)-coefB u v) / (2*coefA u v)
    0 ≤ a → 0 ≤ a+u → 0 ≤ a+v → poly u v a = 0 →
      (numX u a, numY v a) ∈ scaledPoints := by decide

private theorem rootLocation (u v a : ℤ) (hu : -3 ≤ u ∧ u ≤ 3) (hv : -4 ≤ v ∧ v ≤ 4)
    (ha : 0 ≤ a) (hb : 0 ≤ a+u) (hc : 0 ≤ a+v) (hp : poly u v a = 0) :
      (numX u a, numY v a) ∈ scaledPoints := by
  let i : Fin 7 := ⟨(u+3).toNat, by omega⟩
  let j : Fin 9 := ⟨(v+4).toNat, by omega⟩
  have hi : (i.val : ℤ)-3 = u := by dsimp only [i]; omega
  have hj : (j.val : ℤ)-4 = v := by dsimp only [j]; omega
  have hA : coefA u v ≠ 0 := by
    intro hzero
    have hdeg := degenerateChecked i j
    dsimp only at hdeg
    rw [hi,hj] at hdeg
    obtain ⟨hB,hC⟩ := hdeg hzero
    exact hC (by simpa only [poly,hzero,hB,zero_mul,zero_add] using hp)
  have hdisc : (2*coefA u v*a+coefB u v)^2 = disc u v := by
    change _ = coefB u v ^ 2 - 4 * coefA u v * coefC u v
    dsimp only [poly] at hp
    linear_combination 4 * coefA u v * hp
  have hr : Int.sqrt (disc u v) ^ 2 = disc u v := by
    simpa only [pow_two] using (Int.exists_mul_self (disc u v)).mp
      ⟨2*coefA u v*a+coefB u v, by simpa only [pow_two] using hdisc⟩
  have hsgn : ∃ sgn : Bool, 2*coefA u v*a+coefB u v =
      if sgn then Int.sqrt (disc u v) else -Int.sqrt (disc u v) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hdisc.trans hr.symm) with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨sgn,hs⟩ := hsgn
  have ha' : ((if sgn then Int.sqrt (disc u v) else -Int.sqrt (disc u v))-coefB u v) /
      (2*coefA u v) = a := by
    rw [← hs,add_sub_cancel_right,Int.mul_ediv_cancel_left _ (mul_ne_zero (by decide) hA)]
  have hh := rootsChecked i j sgn
  dsimp only at hh
  have htab : (sqrtTable i j : ℤ) = Int.sqrt (disc u v) := by
    rw [Int.sqrt, ← hi, ← hj]
    exact_mod_cast Nat.eq_sqrt'.mpr (sqrtChecked i j)
  rw [htab,hi,hj,ha'] at hh
  exact hh ha hb hc hp

theorem target_bound : AnningErdosTriangle345IntegerLocusCapBound (6) := by
  classical
  refine ⟨by norm_num, coordinateList.toFinset, ?_, ?_⟩
  · exact_mod_cast (List.toFinset_card_le coordinateList)
  · rintro p ⟨a,b,c,ha,hb,hc⟩
    let z : ℂ := ⟨p 0,p 1⟩
    have z₀ : ‖z‖ = (a : ℝ) := by
      apply (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa only [z, pow_two] using ha
    have z₁ : ‖z-3‖ = (b : ℝ) := by
      apply (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa [z, pow_two] using hb
    have z₂ : ‖z-4*Complex.I‖ = (c : ℝ) := by
      apply (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa [z, Complex.mul_re, Complex.mul_im, pow_two] using hc
    have hb₃ : |(b:ℝ)-a| ≤ 3 := by
      have h := abs_norm_sub_norm_le z (z-3)
      rw [z₀,z₁,sub_sub_cancel,Complex.norm_ofNat,abs_sub_comm] at h
      exact h
    have hc₄ : |(c:ℝ)-a| ≤ 4 := by
      have h := abs_norm_sub_norm_le z (z-4*Complex.I)
      rw [z₀,z₂,sub_sub_cancel,norm_mul,Complex.norm_ofNat,Complex.norm_I,mul_one,abs_sub_comm] at h
      exact h
    let u : ℤ := (b : ℤ)-a
    let v : ℤ := (c : ℤ)-a
    have hu : -3 ≤ u ∧ u ≤ 3 := by
      have hh := abs_le.mp hb₃
      dsimp only [u]
      exact_mod_cast hh
    have hv : -4 ≤ v ∧ v ≤ 4 := by
      have hh := abs_le.mp hc₄
      dsimp only [v]
      exact_mod_cast hh
    have hx : 6 * p 0 = (numX u a : ℝ) := by
      dsimp only [numX,u]
      push_cast
      nlinarith only [ha,hb]
    have hy : 8 * p 1 = (numY v a : ℝ) := by
      dsimp only [numY,v]
      push_cast
      nlinarith only [ha,hc]
    have hraw : (576:ℝ)*(a:ℝ)^2 = 16*(numX u a:ℝ)^2+9*(numY v a:ℝ)^2 := by
      rw [← hx,← hy]
      linear_combination -576*ha
    have hpReal : (poly u v a : ℝ) = 0 := by
      dsimp only [poly, coefA, coefB, coefC, numX, numY] at *
      push_cast at *
      linear_combination -hraw
    have hpInt : poly u v a = 0 := by exact_mod_cast hpReal
    have ha' : (0 : ℤ) ≤ a := Int.natCast_nonneg _
    have hb' : 0 ≤ (a : ℤ)+u := by dsimp only [u]; omega
    have hc' : 0 ≤ (a : ℤ)+v := by dsimp only [v]; omega
    have hpt := rootLocation u v a hu hv ha' hb' hc' hpInt
    apply List.mem_toFinset.mpr
    have he : p = fromNumerators (numX u a,numY v a) := by
      funext i
      fin_cases i
      · change p 0 = (numX u a : ℝ) / 6
        linarith
      · change p 1 = (numY v a : ℝ) / 8
        linarith
    rw [he]
    exact fromNumerators_mem _ hpt

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
