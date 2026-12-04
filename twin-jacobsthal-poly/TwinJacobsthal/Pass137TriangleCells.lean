import TwinJacobsthal.Pass137LogLayers

namespace TwinJacobsthal.Pass137
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP Pass103 Pass104 Pass105 Pass136
noncomputable section

def edge (i : ℕ) : ℝ := 1+(i:ℝ)/32

def cell (q i : ℕ) : Finset ℕ :=
  primeJWindow q ((q:ℝ)^edge (i+1)) \ primeJWindow q ((q:ℝ)^edge i)

def massNumerator (i : ℕ) : ℕ := 2000000/(33+i)-12

def massFloor (i : ℕ) : ℝ := (massNumerator i:ℝ)/10^6

theorem mem_cell {q i p : ℕ} (hq : 1 < q) :
    p ∈ cell q i ↔ p.Prime ∧ (q:ℝ)^edge i < (p:ℝ) ∧ (p:ℝ) ≤ (q:ℝ)^edge (i+1) := by
  have hq1 : (1:ℝ) < q := by exact_mod_cast hq
  have hq0 : 0 < (q:ℝ) := by linarith
  have hle : (q:ℝ) ≤ (q:ℝ)^edge i := by
    nth_rw 1 [← Real.rpow_one (q:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hq1.le (by unfold edge; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])
  simp only [cell, Finset.mem_sdiff, mem_primeJWindow (Real.rpow_nonneg hq0.le _)]
  constructor
  · rintro ⟨⟨hprime,hlo,hhi⟩,hn⟩
    exact ⟨hprime,lt_of_not_ge (fun h => hn ⟨hprime,hlo,h⟩),hhi⟩
  · rintro ⟨hprime,hlo,hhi⟩
    exact ⟨⟨hprime,hle.trans hlo.le,hhi⟩,fun h => (not_le_of_gt hlo) h.2.2⟩

theorem cells_disjoint {q i j : ℕ} (hq : 1 < q) (hij : i ≠ j) :
    Disjoint (cell q i) (cell q j) := by
  have hz : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  have aux : ∀ {a b}, a < b → Disjoint (cell q a) (cell q b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro p hp hr
    have hb : edge (a+1) ≤ edge b := by
      have h : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
      unfold edge
      push_cast
      linarith
    exact (not_le_of_gt ((mem_cell hq).mp hr).2.1)
      (((mem_cell hq).mp hp).2.2.trans (Real.rpow_le_rpow_of_exponent_le hz hb))
  rcases lt_or_gt_of_ne hij with h|h
  · exact aux h
  · exact (aux h).symm

theorem prefix_mass {q : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ)) {Y : ℝ} (hy : 1 ≤ Y) :
    |firstMass (primeJWindow q ((q:ℝ)^Y)) jWeight-2*Real.log Y| ≤ 6/10^6 := by
  have hq1 : (1:ℝ) < q := by linarith [Real.add_one_le_exp (600000:ℝ)]
  have hq0 : (0:ℝ) < q := by linarith
  have hqY : (q:ℝ) ≤ (q:ℝ)^Y := by
    nth_rw 1 [← Real.rpow_one (q:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hq1.le hy
  have h := mass_error_high hq hqY
  rw [jWindowModel, Real.log_rpow hq0, Real.log_mul (by linarith : Y ≠ 0)
    (Real.log_pos hq1).ne', add_sub_cancel_right] at h
  norm_num at *
  exact h

theorem cell_mass_floor {q i : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ)) (hi : i < 32) :
    massFloor i ≤ ∑ p ∈ cell q i,jWeight p := by
  have hq1 : (1:ℝ) < q := by linarith [Real.add_one_le_exp (600000:ℝ)]
  have hq0 : (0:ℝ) < q := by linarith
  let a := edge i
  let b := edge (i+1)
  have ha : 1 ≤ a := by dsimp [a,edge]; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  have hab : a ≤ b := by dsimp [a,b,edge]; push_cast; linarith
  have hb : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hA := (abs_le.mp (prefix_mass hq ha)).2
  have hB := (abs_le.mp (prefix_mass hq (ha.trans hab))).1
  have hsubset : primeJWindow q ((q:ℝ)^a) ⊆ primeJWindow q ((q:ℝ)^b) := by
    intro p hp
    obtain ⟨hpr,hlo,hhi⟩ := (mem_primeJWindow (Real.rpow_nonneg hq0.le _)).mp hp
    exact (mem_primeJWindow (Real.rpow_nonneg hq0.le _)).mpr
      ⟨hpr,hlo,hhi.trans (Real.rpow_le_rpow_of_exponent_le hq1.le hab)⟩
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos hb ha0)
  rw [Real.log_div hb.ne' ha0.ne', inv_div] at hl
  have hratio : 1-a/b = 1/(33+(i:ℝ)) := by
    dsimp [a,b,edge]
    push_cast
    field_simp <;> ring
  rw [hratio] at hl
  have hN : 12 ≤ 2000000/(33+i) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    omega
  have hfloor : massFloor i ≤ 2/(33+(i:ℝ))-12/10^6 := by
    have h := Nat.div_mul_le_self 2000000 (33+i)
    have h' : ((2000000/(33+i):ℕ):ℝ)*(33+(i:ℝ)) ≤ 2000000 := by exact_mod_cast h
    unfold massFloor massNumerator
    rw [Nat.cast_sub hN]
    have hz : (0:ℝ) < 33+(i:ℝ) := by positivity
    have hh := (le_div_iff₀ hz).mpr h'
    rw [← mul_one_div (2000000:ℝ)] at hh
    rw [← mul_one_div (2:ℝ)]
    linarith only [hh]
  have he : (∑ p ∈ cell q i, jWeight p) =
      firstMass (primeJWindow q ((q:ℝ)^b)) jWeight -
        firstMass (primeJWindow q ((q:ℝ)^a)) jWeight := by
    change _ = (∑ p ∈ primeJWindow q ((q:ℝ)^b), jWeight p) -
      (∑ p ∈ primeJWindow q ((q:ℝ)^a), jWeight p)
    rw [eq_sub_iff_add_eq]
    exact Finset.sum_sdiff hsubset
  rw [he]
  rw [← mul_one_div (2:ℝ)] at hfloor
  linarith only [hfloor,hl,hA,hB]

end
end TwinJacobsthal.Pass137
