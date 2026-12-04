import TwinJacobsthal.Pass163ScheduleSound
import TwinJacobsthal.Pass128MeshCounts

namespace TwinJacobsthal.Pass163
open Pass127 Pass128 Pass139 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

theorem full_norm_interval_lower {z : ℝ} {w : Weight}
    (h : SieveLower (strictSievePrimes z) w) (B : ℕ → Finset ℕ)
    (hB : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*(sieveMain (strictSievePrimes z) w (fun p => 2/(p:ℚ)):ℝ)-fullNorm z w ≤
      strictIntervalCount z B L := by
  obtain ⟨A,hA⟩ := Pass124.extend_two ((strictSievePrimes z).sort (· ≤ ·))
    (fun p hp => (mem_strictSievePrimes z p |>.mp ((Finset.mem_sort (· ≤ ·)).mp hp)).2.1) B
    (fun p hp => hB p ((Finset.mem_sort (· ≤ ·)).mp hp))
    (fun p hp => hcard p ((Finset.mem_sort (· ≤ ·)).mp hp))
  have hA' p (hp : p ∈ strictSievePrimes z) := hA p ((Finset.mem_sort (· ≤ ·)).mpr hp)
  have hAcount := buchstab_interval_lower
    (fun p hp => (mem_strictSievePrimes z p |>.mp hp).1) A
    (fun p hp r hr => Finset.mem_range.mp ((hA' p hp).2.1 hr))
    (fun p hp => (hA' p hp).2.2) L w h
  have hempty : nontrivialSieveRemainder (strictSievePrimes z) w (fun _ => 2) ≤
      sieveRemainder (strictSievePrimes z) w (fun _ => 2) := by
    rw [sieveRemainder_eq_nontrivial]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hAcount' : (L:ℝ)*(sieveMain (strictSievePrimes z) w (fun p => 2/(p:ℚ)):ℝ) -
      (nontrivialSieveRemainder (strictSievePrimes z) w (fun _ => 2):ℝ) ≤ strictIntervalCount z A L := by
    exact_mod_cast hAcount
  refine ((sub_le_sub_left (Rat.cast_le.mpr hempty) _).trans hAcount').trans (Nat.cast_le.mpr ?_)
  apply Finset.card_le_card
  intro t ht
  obtain ⟨ht,hs⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨ht,fun p hp hb => hs p hp ((hA' p hp).1 hb)⟩

/-- A rounded row gives an interval count with its explicit loss and full
remainder, when the interval length covers that row's level. -/
theorem count_of_valid_lower {z : ℝ} {t : ℕ} {R : Row} {w : Weight}
    (h : Valid true R t z w) (B : ℕ → Finset ℕ)
    (hB : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) (L : ℕ)
    (hL : z^((2*t:ℕ)/1024:ℝ) ≤ L) {c : ℝ}
    (hc : c ≤ ((D:ℝ)-R.cost)/D-(R.cost:ℝ)/10^76) :
    c*(L:ℝ)*sieveV z ≤ strictIntervalCount z B L := by
  have hM : (D:ℝ)-R.cost ≤ scaledMain D z w := by
    have hs : (D:ℝ)-scaledMain D z w ≤ R.cost := h.main
    linarith only [hs]
  have hm := scaledMain_lower (by norm_num [D] : 0 < (D:ℝ)) w hM
  have hp : 0 ≤ (L:ℝ)*sieveV z := mul_nonneg (Nat.cast_nonneg _) (sieveV_pos z).le
  have hn := h.norm
  have hn' : fullNorm z w ≤ (L:ℝ)*sieveV z*((R.cost:ℝ)/10^76) := by
    apply hn.trans
    calc
      _ = z^((2*t:ℕ)/1024:ℝ)*(sieveV z*((R.cost:ℝ)/10^76)) := by unfold rowScale; ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hL (mul_nonneg (sieveV_pos z).le (by positivity))
  have hb := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg L)
  have hfinal := mul_le_mul_of_nonneg_right hc hp
  refine (le_trans ?_ (full_norm_interval_lower h.sign B hB hcard L))
  linarith only [hn',hb,hfinal]

end
end TwinJacobsthal.Pass163
