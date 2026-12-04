import TwinJacobsthal.Pass132PrimeMoment
import TwinJacobsthal.Pass126FiniteAbel

namespace TwinJacobsthal.Pass134
open Goldbach.ArithmeticSupports Pass107 Pass126 Pass132
noncomputable section
set_option maxHeartbeats 3500000

def gridPoint (n k : ℕ) : ℝ := (k:ℝ)/n

def secantQ (n : ℕ) (r : ℚ) (k : ℕ) : ℚ :=
  (r^(k+1)-1)*(n:ℚ)/(k+1:ℕ)

def gridTilt (n : ℕ) (r : ℚ) : ℝ := (n:ℝ)*Real.log (r:ℝ)

theorem gridPoint_mono (n : ℕ) : Monotone (gridPoint n) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg _)

theorem grid_exp_secant {n : ℕ} (hn : 0 < n) {r : ℚ} (hr : 0 < r) (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ gridPoint n (k+1)) :
    Real.exp (gridTilt n r*t)-1 ≤ (secantQ n r k:ℝ)*t := by
  let b := gridPoint n (k+1)
  have hb' : 0 < b := by unfold b gridPoint; positivity
  have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (gridTilt n r*b))
    (sub_nonneg.mpr ((div_le_one hb').mpr hb)) (div_nonneg ht hb'.le)
    (show (1-t/b)+t/b=1 by ring)
  have hx : (1-t/b)*0+(t/b)*(gridTilt n r*b)=gridTilt n r*t := by field_simp; ring
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : Real.exp (gridTilt n r*b) = (r:ℝ)^(k+1) := by
    rw [show gridTilt n r*b=((k+1:ℕ):ℝ)*Real.log (r:ℝ) by
        unfold b gridTilt gridPoint
        field_simp <;> ring,Real.exp_nat_mul,Real.exp_log (by exact_mod_cast hr)]
  simp only [smul_eq_mul,hx,Real.exp_zero,he,mul_one] at hc
  calc
    _ ≤ (1-t/b)+(t/b)*(r:ℝ)^(k+1)-1 := sub_le_sub_right hc 1
    _ = _ := by
      unfold secantQ b gridPoint
      push_cast
      field_simp <;> ring

/-- The partial grid covers precisely the interval from zero through its endpoint. -/
theorem grid_cut_bound {n : ℕ} (hn : 0 < n) {r : ℚ} (hr : 0 < r) {t : ℝ}
    (ht : 0 ≤ t) (m : ℕ) (hm : t ≤ gridPoint n m) :
    Real.exp (gridTilt n r*t)-1 ≤
      (∑ k ∈ Finset.range m, (secantQ n r k:ℝ)*
        (cut (gridPoint n (k+1)) t-cut (gridPoint n k) t))*t := by
  induction m with
  | zero =>
    have ht0 : t=0 := le_antisymm (by simpa [gridPoint] using hm) ht
    simp [ht0]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases hp : t ≤ gridPoint n m
    · simpa only [cut,if_pos hm,if_pos hp,sub_self,mul_zero,add_zero] using ih hp
    · have hs : (∑ k ∈ Finset.range m, (secantQ n r k:ℝ)*
            (cut (gridPoint n (k+1)) t-cut (gridPoint n k) t)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk' : k+1 ≤ m := Finset.mem_range.mp hk
        have h₁ : ¬ t ≤ gridPoint n (k+1) := fun h => hp (h.trans (gridPoint_mono n hk'))
        have h₂ : ¬ t ≤ gridPoint n k := fun h => hp (h.trans (gridPoint_mono n (by omega)))
        simp [cut,h₁,h₂]
      rw [hs]
      simpa only [cut,if_pos hm,if_neg hp,sub_zero,mul_one,zero_add] using grid_exp_secant hn hr m ht hm

/-- Finite secant sum together with a single cumulative prime error. -/
theorem prime_secant_grid {q : ℕ} (hq : Real.exp 6000 ≤ (q:ℝ)) (m : ℕ)
    {r : ℚ} (hr : 0 < r) (hw : ∀ k ≤ m, 0 ≤ secantQ (m+1) r k)
    (hmono : ∀ k < m, secantQ (m+1) r k ≤ secantQ (m+1) r (k+1)) :
    (∑ p ∈ roughPrimes q, (2/(p:ℝ))*(Real.exp (gridTilt (m+1) r*logTime q p)-1)) ≤
      ((∑ k ∈ Finset.range (m+1), secantQ (m+1) r k : ℚ):ℝ)*(2/(m+1:ℕ)) +
        (secantQ (m+1) r m:ℝ)/500 := by
  let P := roughPrimes q
  let t := logTime q
  let b := gridPoint (m+1)
  let A := fun k => prefixMean P t (b k)
  let w := fun k => (secantQ (m+1) r k:ℝ)
  have hm : 0 < m+1 := by omega
  have he : b (m+1)=1 := by dsimp [b,gridPoint]; exact div_self (by positivity)
  have hq1 : 1 < (q:ℝ) := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hb : ∀ k ≤ m+1, |A k - 2*b k - 0| ≤ 1/1000 := by
    intro k hk
    have e := prime_prefix_enclosure hq (v:=b k) (by dsimp [b,gridPoint]; positivity)
      ((gridPoint_mono (m+1) hk).trans_eq he)
    exact abs_le.mpr ⟨by dsimp [A]; linarith only [e.1],by dsimp [A]; linarith only [e.2]⟩
  have habel := cumulative_weighted_upper w A (fun k => 2*b k) m 0 (1/1000) hb
  rw [variationCost_of_monotone w m (fun k hk => by dsimp [w]; exact_mod_cast hw k hk)
    (fun k hk => by dsimp [w]; exact_mod_cast hmono k hk)] at habel
  have hs : (∑ k ∈ Finset.range (m+1), w k*(2*b (k+1)-2*b k)) =
      ((∑ k ∈ Finset.range (m+1), secantQ (m+1) r k : ℚ):ℝ)*(2/(m+1:ℕ)) := by
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [b,gridPoint,w]
    push_cast
    ring
  rw [hs] at habel
  calc
    _ ≤ ∑ p ∈ P, (2/(p:ℝ))*
        ((∑ k ∈ Finset.range (m+1), w k*(cut (b (k+1)) (t p)-cut (b k) (t p)))*t p) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨ht,ht1⟩ := prime_log_time_bounds hq1 hp
      have ht' : t p ≤ b (m+1) := by rw [he]; exact ht1
      exact mul_le_mul_of_nonneg_left (grid_cut_bound hm hr ht _ ht') (by positivity)
    _ = ∑ k ∈ Finset.range (m+1), w k*(A (k+1)-A k) := by
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [A,prefixMean,← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ ≤ _ := by dsimp [w] at habel; linarith only [habel]

end
end TwinJacobsthal.Pass134
