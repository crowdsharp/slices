import Pass72Weights
import Pass70ProductCheck
import Pass71HeadTotal

namespace TwinBrunSieve.Certificate72
open Certificate70 Certificate71
open scoped BigOperators

noncomputable def head (f : Nat → ℝ) (n : Nat) : ℝ :=
  ∑ p ∈ Finset.range (n+1), if 5 ≤ p ∧ p.Prime then f p else 0

theorem head_step (f : Nat → ℝ) (n : Nat) :
    head f (n+1) = head f n + if 5 ≤ n+1 ∧ (n+1).Prime then f (n+1) else 0 :=
  Finset.sum_range_succ _ _

theorem flag_iff {p : Nat} (hb : p<180000) :
    (decide (p%2=1) && certifiedPrime p) = true ↔ 5 ≤ p ∧ p.Prime := by
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    have hp := certifiedPrime_sound h.2
    have hh := h.2
    simp only [certifiedPrime,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact ⟨hh.1.1,hp⟩
  · rintro ⟨h5,hp⟩
    refine ⟨hp.eq_two_or_odd.resolve_left (by omega),?_⟩
    simp only [certifiedPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨⟨h5,hb⟩,?_⟩
    intro d hd
    by_cases he : d=p
    · exact Or.inl he
    refine Or.inr fun hm => ?_
    have hx := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm)
    have ht : ∀ t ∈ smallPrimes, 2 ≤ t := by decide
    have := ht d hd
    omega

theorem product_step {p : Nat} (hp : 3 ≤ p) (u : Nat) :
    (lowerProduct u p:ℝ)/10^15 ≤ (u:ℝ)/10^15 * prefixFactor p := by
  have h := (floor_fraction (a:=u*p*(p-2)) (b:=(p-1)^2) (pow_pos (by omega) 2)).1
  change (lowerProduct u p:ℝ) ≤ _ at h
  push_cast [Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_sub (by omega : 1 ≤ p)] at h
  rw [prefixFactor,if_neg (by omega : p≠2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<10^15)).mpr
  convert h using 1 <;> ring

structure Bounds (z : Nat → ℝ) (n : Nat) (s : Totals) : Prop where
  sLo : (s.slopeLo:ℝ)/10^15 ≤ head (fun p => slope p (z p)) n
  sHi : head (fun p => slope p (z p)) n ≤ (s.slopeHi:ℝ)/10^15
  cLo : (s.curveLo:ℝ)/10^15 ≤ head (fun p => curvature p (z p)) n
  cHi : head (fun p => curvature p (z p)) n ≤ (s.curveHi:ℝ)/10^15
  prod : (s.productLo:ℝ)/10^15 ≤ twinPrefix n

def Enclosed (z : Nat → ℝ) : Prop := ∀ p, 5 ≤ p → p < 180000 →
    (logLo p:ℝ)/1000000000000 ≤ z p ∧ z p ≤ (logHi p:ℝ)/1000000000000

theorem initial (z : Nat → ℝ) : Bounds z 3 ⟨0,0,0,0,750000000000000⟩ := by
  constructor <;> norm_num [head,Finset.sum_range_succ,twinPrefix,Finset.prod_range_succ,prefixFactor,Nat.prime_three,Nat.not_prime_zero,Nat.not_prime_one]

theorem advance_bounds {n : Nat} {z : Nat → ℝ} {s : Totals} (hz : Enclosed z)
    (hn : 3 ≤ n) (hb : n+1<180000) (hs : Bounds z n s) : Bounds z (n+1) (advance s (n+1)) := by
  unfold advance
  by_cases h : 5 ≤ n+1 ∧ (n+1).Prime
  · rw [if_pos ((flag_iff hb).2 h)]
    have hl := hz _ h.1 hb
    have sl := slope_bounds h.1 hl
    have cu := curve_bounds h.1 hl
    constructor
    · simp only [head_step,if_pos h,addPrime,Nat.cast_add,add_div]
      exact add_le_add hs.sLo sl.1
    · simp only [head_step,if_pos h,addPrime,Nat.cast_add,add_div]
      exact add_le_add hs.sHi sl.2
    · simp only [head_step,if_pos h,addPrime,Nat.cast_add,add_div]
      exact add_le_add hs.cLo cu.1
    · simp only [head_step,if_pos h,addPrime,Nat.cast_add,add_div]
      exact add_le_add hs.cHi cu.2
    · rw [twinPrefix_step,if_pos h.2]
      exact (product_step (p:=n+1) (by omega) s.productLo).trans
        (mul_le_mul_of_nonneg_right hs.prod (factor_unit_interval h.2).1.le)
  · rw [if_neg (fun hf => h ((flag_iff hb).1 hf))]
    have hc : ¬ (n+1).Prime := by
      intro hp
      have ho := hp.eq_two_or_odd
      exact h ⟨by omega,hp⟩
    constructor <;> simp only [head_step,twinPrefix_step,if_neg h,if_neg hc,mul_one,add_zero] <;>
      first | exact hs.sLo | exact hs.sHi | exact hs.cLo | exact hs.cHi | exact hs.prod

theorem sweep_bounds {n k : Nat} {z : Nat → ℝ} {s : Totals} (hz : Enclosed z)
    (hn : 3 ≤ n) (hb : n+k<180000) (hs : Bounds z n s) : Bounds z (n+k) (sweep n k s) := by
  induction k generalizing n s with
  | zero => simpa [sweep] using hs
  | succ k ih =>
    simpa only [sweep,Nat.add_assoc,Nat.add_comm 1 k] using
      ih (n:=n+1) (by omega) (by omega) (advance_bounds hz hn (by omega) hs)

theorem checked_head {z : Nat → ℝ} (hz : Enclosed z) :
    Bounds z 179999 ⟨451370836841058,451370852397159,4236907745739963,4236908067064093,660162096918415⟩ := by
  have h := sweep_bounds (n:=3) (k:=179996) hz (by decide) (by decide) (initial z)
  rw [finite_head_totals] at h
  exact h
end TwinBrunSieve.Certificate72
