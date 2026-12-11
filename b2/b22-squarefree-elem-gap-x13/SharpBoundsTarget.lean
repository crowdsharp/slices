import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace SharpBounds

/-- Airtight Mathlib-bound spec: elementary squarefree gap exponent `θ`.
    There exists `C > 0` such that every interval `(x, x + C * x^θ]` for `x ≥ 1`
    contains a squarefree integer (elementary bound `θ = 1/3`; Roth 1951 / Filaseta-Trifonov reach `1/5`). -/
def B22SquarefreeElemGapX13Bound (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    ∃ n : ℕ, x < (n : ℝ) ∧ (n : ℝ) ≤ x + C * x ^ θ ∧ Squarefree n

end SharpBounds

namespace SharpBounds
open Finset
private theorem inv_sq_sum (b : ℕ) (hb : 2 ≤ b) :
    (∑ d ∈ Icc 2 b, 1/(d:ℝ)^2) ≤ 3/4 - 1/(b:ℝ) := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    have h' : 0 < (b:ℝ)+1 := by positivity
    push_cast
    have hstep : 1 / ((b:ℝ)+1)^2 ≤ 1/(b:ℝ) - 1/((b:ℝ)+1) := by field_simp; nlinarith
    linarith
private theorem integer_gap (n r : ℕ) (hr : 16 ≤ r) (hn : n ≤ r^3) :
    ∃ k ∈ Icc (n+1) (n+256*r), Squarefree k := by
  classical
  let H := 256*r
  let S := Icc (n+1) (n+H)
  let A (d : ℕ) := (Icc (n/(d*d)) ((n+H)/(d*d))).image (fun m => m*(d*d))
  let D (m : ℕ) := (Icc 1 (n+H)).filter (fun d => 16*r < d ∧ n < m*d^2 ∧ m*d^2 ≤ n+H)
  let B (m : ℕ) := (D m).image (fun d => m*d^2)
  have ha (d : ℕ) : ((A d).card:ℝ) ≤ (H:ℝ)/(d:ℝ)^2+2 := by
    have c := Finset.card_image_le (s := Icc (n/(d*d)) ((n+H)/(d*d))) (f := fun m => m*(d*d))
    rw [Nat.card_Icc] at c
    have hh := Nat.add_div_le_div_add_div_add_one n H (d*d)
    have hnat : (A d).card ≤ H/(d*d)+2 := by
      change ((Icc (n/(d*d)) ((n+H)/(d*d))).image _).card ≤ _
      exact c.trans (by have h₀ := Nat.zero_le (H/(d*d)); omega)
    have t := Nat.cast_div_le (α:=ℝ) (m:=H) (n:=d*d)
    push_cast at t
    have := (show ((A d).card:ℝ) ≤ (H/(d*d):ℕ)+ (2:ℝ) by exact_mod_cast hnat)
    rw [pow_two]; linarith
  have hb (m : ℕ) (hm : 1≤m) : (B m).card ≤ 16 := by
    apply Finset.card_image_le.trans
    by_cases he : (D m).Nonempty
    · let u := (D m).min' he
      have hu := (mem_filter.mp ((D m).min'_mem he)).2
      have sub : D m ⊆ Icc u (u+15) := by
        intro d hd
        refine mem_Icc.mpr ⟨(D m).min'_le _ hd,?_⟩
        by_contra! h
        have hle : u+16 ≤ d := by omega
        have hl := Nat.mul_le_mul_left m (Nat.pow_le_pow_left hle 2)
        have hg := Nat.mul_le_mul_right (32*u+256) hm
        have hd' := (mem_filter.mp hd).2
        dsimp [H] at hd'
        nlinarith only [hl,hg,hu.1,hu.2.1,hd'.2.2]
      exact (card_le_card sub).trans (by rw [Nat.card_Icc];omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]; simp
  by_contra! h
  have covers : S ⊆ ((Icc 2 (16*r)).biUnion A) ∪ ((Icc 1 r).biUnion B) := by
    intro k hk
    have hk' := mem_Icc.mp hk
    have ns := h k hk
    change ¬ (∀ d : ℕ, d*d ∣ k → IsUnit d) at ns
    push_neg at ns
    obtain ⟨d,⟨m,hmul⟩,hnu⟩ := ns
    have dk : k=m*d^2 := by rw [hmul];ring
    have d0 : 0 < d := by
      by_contra! hz
      have z : d=0 := by omega
      rw [z] at hmul
      simp at hmul
      omega
    have m0 : 0 < m := by
      by_contra! hz
      have z : m=0 := by omega
      rw [z] at hmul
      simp at hmul
      omega
    have d2 : 2≤d := by rw [Nat.isUnit_iff] at hnu;omega
    by_cases hs : d≤16*r
    · apply mem_union_left
      apply mem_biUnion.mpr
      refine ⟨d,mem_Icc.mpr ⟨d2,hs⟩,mem_image.mpr ⟨m,mem_Icc.mpr ⟨?_,?_⟩,by rw [dk,pow_two]⟩⟩
      · have hh := Nat.div_le_div_right (c:=d*d) (show n≤k by omega)
        rw [hmul,Nat.mul_div_cancel_left _ (by positivity)] at hh
        exact hh
      · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [← pow_two,← dk]; exact hk'.2)
    · apply mem_union_right
      apply mem_biUnion.mpr
      have hpow : (2*r)^2 ≤ d^2 := Nat.pow_le_pow_left (by omega) 2
      have hbig : m ≤ r := by
        by_contra! hmr
        have t := Nat.mul_le_mul (show r+1≤m by omega) hpow
        have t' : 16^2 ≤ r^2 := Nat.pow_le_pow_left hr 2
        have t'' := Nat.mul_le_mul_right r t'
        have upper : m*d^2 ≤ n+256*r := dk ▸ hk'.2
        nlinarith only [t,t'',upper,hn,t',hr]
      refine ⟨m,mem_Icc.mpr ⟨m0,hbig⟩,mem_image.mpr ⟨d,mem_filter.mpr ⟨?_,by omega,by omega,by omega⟩,dk.symm⟩⟩
      apply mem_Icc.mpr
      have hl : d ≤ m*d^2 := by
        calc d ≤ d*d := Nat.le_mul_of_pos_left _ d0
             _ ≤ m*d^2 := by rw [sq];exact Nat.le_mul_of_pos_left _ m0
      omega
  have cs := (card_le_card covers).trans (Finset.card_union_le _ _)
  have ca := Finset.card_biUnion_le (s:=Icc 2 (16*r)) (t:=A)
  have cb := Finset.card_biUnion_le (s:=Icc 1 r) (t:=B)
  have cntB : (∑ m ∈ Icc 1 r, (B m).card) ≤ r*16 := by
    calc
      _ ≤ ∑ _m ∈ Icc 1 r, 16 := sum_le_sum fun m hm => hb m (mem_Icc.mp hm).1
      _ = _ := by simp [Nat.card_Icc]
  have cntA := Finset.sum_le_sum (s:=Icc 2 (16*r)) (fun d _ => ha d)
  rw [Finset.sum_add_distrib] at cntA
  simp_rw [div_eq_mul_inv] at cntA
  rw [← Finset.mul_sum] at cntA
  have si := inv_sq_sum (16*r) (by omega)
  simp only [one_div] at si
  have si' : (∑ d ∈ Icc 2 (16*r), ((d:ℝ)^2)⁻¹) ≤ 3/4 := si.trans (sub_le_self _ (by positivity))
  have sc : (Icc 2 (16*r)).card ≤ 16*r := by rw [Nat.card_Icc];omega
  have hs : S.card = H := by simp [S,Nat.card_Icc]
  have comb : H ≤ (∑ d ∈ Icc 2 (16*r), (A d).card) + r*16 := by omega
  have cr : (H:ℝ) ≤ (∑ d ∈ Icc 2 (16*r), ((A d).card:ℝ)) + (r:ℝ)*16 := by exact_mod_cast comb
  have mulb := mul_le_mul_of_nonneg_left si' (show 0≤(H:ℝ) by positivity)
  simp only [sum_const,nsmul_eq_mul] at cntA
  have sc' : ((Icc 2 (16*r)).card:ℝ) ≤ 16*(r:ℝ) := by exact_mod_cast sc
  have hr' : 16 ≤ (r:ℝ) := by exact_mod_cast hr
  dsimp [H] at cr cntA mulb
  push_cast at cr cntA mulb
  linarith
theorem target_bound : B22SquarefreeElemGapX13Bound (1/3) := by
  refine ⟨4608,by norm_num,?_⟩
  intro x hx
  let y := x^((1:ℝ)/3)
  have hy : 1 ≤ y := Real.one_le_rpow hx (by norm_num)
  have hy3 : y^3=x := by
    dsimp only [y]
    rw [← Real.rpow_mul_natCast (by linarith : 0≤x)]
    norm_num
  let r := ⌈y⌉₊+16
  have hr : 16≤r := by dsimp [r];omega
  have hyr : y ≤ (r:ℝ) := by dsimp [r];push_cast;linarith [Nat.le_ceil y]
  have hrx : (r:ℝ) ≤ y+17 := by dsimp [r];push_cast;linarith [Nat.ceil_lt_add_one (by linarith : 0≤y)]
  have hnx := Nat.floor_le (by linarith : 0≤x)
  have hnr : ⌊x⌋₊ ≤ r^3 := by
    have hh := pow_le_pow_left₀ (by linarith : 0≤y) hyr 3
    rw [hy3] at hh
    exact_mod_cast hnx.trans hh
  obtain ⟨k,hk,hs⟩ := integer_gap ⌊x⌋₊ r hr hnr
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  have hl' : (⌊x⌋₊:ℝ)+1 ≤ k := by exact_mod_cast hl
  have hu' : (k:ℝ) ≤ (⌊x⌋₊:ℝ)+256*(r:ℝ) := by exact_mod_cast hu
  exact ⟨k,(Nat.lt_floor_add_one x).trans_le hl', by change (k:ℝ) ≤ x+4608*y;linarith,hs⟩
end SharpBounds
#print axioms SharpBounds.target_bound
