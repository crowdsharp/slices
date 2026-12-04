import TwinJacobsthal.Pass108Global
import TwinJacobsthal.Pass107Full
namespace TwinJacobsthal.Pass108
open Goldbach Goldbach.LogDP Goldbach.ArithmeticSupports Pass107
noncomputable section

def shiftProduct (y : ℝ) (k : ℕ) := ∏ j ∈ Finset.range k,(y+(j:ℝ)+1)

theorem shifted_tail_product {q : ℕ} (hq : 1<(q:ℝ)) {y : ℝ} (hy : 0≤y) (k : ℕ) :
    shiftProduct y k*(1-arithmetic q (y+k))≤2^k*(1-arithmetic q y) := by
  induction k with
  | zero => simp [shiftProduct]
  | succ k ih =>
    have h := tail_two_all hq (y+k+1)
    rw [show y+(k:ℝ)+1-1=y+k by ring] at h
    have hp : 0≤shiftProduct y k := Finset.prod_nonneg (fun j _ => by positivity)
    have hs := mul_le_mul_of_nonneg_left h hp
    rw [shiftProduct,Finset.prod_range_succ,Nat.cast_succ,pow_succ]
    change shiftProduct y k*(y+(k:ℝ)+1)*(1-arithmetic q (y+((k:ℝ)+1)))≤_
    rw [←add_assoc]; linarith only [hs,ih]

private theorem lower_of_step {q : ℕ} (hq : 1<(q:ℝ)) {k : ℕ} {c : ℝ} (h : 1-arithmetic q k≤c) :
    1-arithmetic q (k+1:ℕ)≤2*c/((k:ℝ)+1) := by
  have hs := tail_two_all hq ((k:ℝ)+1)
  rw [add_sub_cancel_right] at hs; push_cast
  exact (le_div_iff₀ (by positivity)).mpr (by linarith only [hs,h])

theorem tail_at_five_all {q : ℕ} (hq : 1<(q:ℝ)) : 1-arithmetic q 5≤2/15 := by
  have hp (p : ℕ) (h : p∈roughPrimes q) : 3≤p := by have := (mem_roughPrimes.mp h).2.1; omega
  have h2 : 1-arithmetic q (2:ℕ)≤1 := by
    have hlo : 0≤arithmetic q (2:ℕ) := (normalizedJ_bounds hp _).1
    linarith only [hlo]
  have h3 := lower_of_step hq h2
  have h4 := lower_of_step hq h3
  have h5 := lower_of_step hq h4
  norm_num at h5 ⊢; exact h5

private theorem tail_high_seed {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) : 1-arithmetic q 5≤17952/1000000 := by
  have hs := signed_five_lower hq
  have h := (arithmetic_signed_gap hq (show (5:ℝ)≤5 from le_rfl)).1
  rw [show (q:ℝ)^(5:ℝ)=(q:ℝ)^5 by exact Real.rpow_natCast ..] at h
  linarith only [hs,h]

theorem tail_six_to_eleven {q : ℕ} (hq : 1<(q:ℝ)) {B : ℝ} (hb : 1-arithmetic q 5≤B) :
    (∀ x:ℝ, 6≤x → 1-arithmetic q x≤B/3) ∧
    (∀ x:ℝ, 7≤x → 1-arithmetic q x≤2*B/21) ∧
    (∀ x:ℝ, 8≤x → 1-arithmetic q x≤B/42) ∧
    (∀ x:ℝ, 9≤x → 1-arithmetic q x≤B/189) ∧
    (∀ x:ℝ,10≤x → 1-arithmetic q x≤B/945) ∧
    (∀ x:ℝ,11≤x → 1-arithmetic q x≤2*B/10395) := by
  have h5 : 1-arithmetic q (5:ℕ)≤B := hb
  have h6 := lower_of_step hq h5
  have h7 := lower_of_step hq h6
  have h8 := lower_of_step hq h7
  have h9 := lower_of_step hq h8
  have h10 := lower_of_step hq h9
  have h11 := lower_of_step hq h10
  norm_num at h6 h7 h8 h9 h10 h11
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro x hx <;>
    have m := arithmetic_mono hq.le hx <;> linarith only [m,h6,h7,h8,h9,h10,h11]

/-- Normalized-arithmetic upper-boundary error, global and high-scale. -/
theorem top_boundary {q : ℕ} (hq : 1<(q:ℝ)) {x : ℝ} (hx : 11≤x) :
    1-arithmetic q x≤4/155925 ∧ 1/arithmetic q x-1≤4/155921 := by
  have e := (tail_six_to_eleven hq (tail_at_five_all hq)).2.2.2.2.2 x hx
  constructor
  · linarith only [e]
  · have h : 0<arithmetic q x := by linarith only [e]
    have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<155921/155925)
      (show 155921/155925≤arithmetic q x by linarith only [e])
    linarith only [inv]

theorem top_boundary_high {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {x : ℝ} (hx : 11≤x) :
    1-arithmetic q x≤3454/1000000000 ∧ 1/arithmetic q x-1≤3454/1000000000 := by
  have hqr : 1<(q:ℝ) := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have e := (tail_six_to_eleven hqr (tail_high_seed hq)).2.2.2.2.2 x hx
  constructor
  · linarith only [e]
  · have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1-2*(17952/1000000)/10395)
      (show 1-2*(17952/1000000)/10395≤arithmetic q x by linarith only [e])
    linarith only [inv]

theorem signed_five_global {q : ℕ} (hq : 19≤q) :
    (1-2/((q:ℝ)-4))*(13/15)≤Pass101.signedFour q ((q:ℝ)^5) := by
  have hr : (19:ℝ)≤q := by exact_mod_cast hq
  have hqr : 1<(q:ℝ) := by linarith
  have h := tail_at_five_all hqr
  have hW : (q:ℝ)≤(q:ℝ)^5 := by simpa using pow_le_pow_right₀ hqr.le (show 1≤5 by decide)
  have g := (Pass99.signed_four_gap hq hW le_rfl).2
  have eqn : (q:ℝ)^(5:ℝ)=(q:ℝ)^5 := Real.rpow_natCast .. 
  unfold arithmetic at h; rw [eqn] at h
  let J := normalizedJ (roughPrimes q) ((q:ℝ)^5)
  change J-Pass101.signedFour q ((q:ℝ)^5)≤(2/((q:ℝ)-4))*J at g
  change 1-J≤2/15 at h
  have hf : 0≤1-2/((q:ℝ)-4) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have hh := mul_le_mul_of_nonneg_left (show 13/15≤J by linarith) hf
  linarith only [hh,g]

end
end TwinJacobsthal.Pass108
