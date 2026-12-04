import TwinJacobsthal.Pass98Five
open scoped BigOperators
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP
namespace TwinJacobsthal.Pass99
noncomputable section

/-- Sign control for a product of finite differences with total weight at most one. -/
theorem dilation_bounds (B : Finset ℕ) (a t : ℕ → ℝ) (F : ℝ → ℝ)
    (ha : ∀ p ∈ B, 0 ≤ a p) (ht : ∀ p ∈ B, 1 ≤ t p)
    (hs : ∑ p ∈ B, a p ≤ 1) (hF : ∀ x, 0 ≤ F x) (hm : Monotone F)
    {W : ℝ} (hW : 0 ≤ W) :
    (1-∑ p ∈ B, a p)*F W ≤ dilationSum B (fun p => -a p) t F W ∧
      dilationSum B (fun p => -a p) t F W ≤ F W := by
  classical
  induction B using Finset.induction_on generalizing W with
  | empty => simp [dilationSum_empty]
  | @insert p B hp ih =>
    have hp0 := ha p (by simp)
    have ht1 := ht p (by simp)
    rw [Finset.sum_insert hp] at hs ⊢
    have hsum : ∑ r ∈ B, a r ≤ 1 := by linarith
    have h (x : ℝ) (hx : 0 ≤ x) := ih (fun r hr => ha r (Finset.mem_insert_of_mem hr))
      (fun r hr => ht r (Finset.mem_insert_of_mem hr)) hsum hx
    have h1 := h W hW
    have h2 := h _ (div_nonneg hW (by linarith : 0 ≤ t p))
    have hcut : W/t p ≤ W := (div_le_iff₀ (by linarith : 0<t p)).mpr (by
      nlinarith [mul_le_mul_of_nonneg_left ht1 hW])
    have hhi := mul_le_mul_of_nonneg_left (h2.2.trans (hm hcut)) hp0
    have hlo := mul_nonneg hp0 ((mul_nonneg (sub_nonneg.mpr hsum) (hF _)).trans h2.1)
    rw [dilationSum_insert hp]
    constructor <;> linarith only [h1.1,h1.2,hhi,hlo]

/-- The spacing of odd primes halves the telescoping square-weight estimate. -/
theorem odd_square_mass (B : Finset ℕ) (z : ℕ) (hz : 5 ≤ z)
    (hB : ∀ p ∈ B, z ≤ p ∧ p.Prime) :
    (∑ p ∈ B, (jWeight p)^2) ≤ 2/((z:ℝ)-4) := by
  revert z
  refine Finset.induction_on_min (p := fun B => ∀ z : ℕ, 5 ≤ z →
    (∀ p ∈ B, z ≤ p ∧ p.Prime) → (∑ p ∈ B, (jWeight p)^2) ≤ 2/((z:ℝ)-4)) B ?_ ?_
  · intro z hz _
    have h : (5:ℝ) ≤ z := by exact_mod_cast hz
    simp only [Finset.sum_empty]
    exact div_nonneg (by norm_num) (by linarith)
  · intro p B hmin ih z hz hB
    obtain ⟨hpz,hpp⟩ := hB p (by simp)
    have hp5 := hz.trans hpz
    have hpo := hpp.eq_two_or_odd
    have hr := ih (p+2) (by omega) (by
      intro r hr
      obtain ⟨hrz,hrp⟩ := hB r (Finset.mem_insert_of_mem hr)
      have hro := hrp.eq_two_or_odd
      have hlt := hmin r hr
      exact ⟨by omega,hrp⟩)
    have hpR : (5:ℝ) ≤ p := by exact_mod_cast hp5
    have hzR : (5:ℝ) ≤ z := by exact_mod_cast hz
    have hzp : (z:ℝ) ≤ p := by exact_mod_cast hpz
    have h1 : 0 < (p:ℝ)-4 := by linarith
    have h2 : 0 < (p:ℝ)-2 := by linarith
    have hstep : (jWeight p)^2+2/((p:ℝ)-2) ≤ 2/((p:ℝ)-4) := by
      unfold jWeight
      rw [div_pow, div_add_div _ _ (pow_ne_zero 2 h2.ne') h2.ne',
        div_le_div_iff₀ (mul_pos (sq_pos_of_pos h2) h2) h1]
      nlinarith [sq_nonneg ((p:ℝ)-2)]
    push_cast at hr
    rw [show (p:ℝ)+2-4=(p:ℝ)-2 by ring] at hr
    rw [Finset.sum_insert (fun h => (lt_irrefl p) (hmin p h))]
    exact (add_le_add_left hr _).trans (hstep.trans
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)))

theorem normalized_signed_gap {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {q : ℕ} (hq : 6 ≤ q)
    (hBq : ∀ p ∈ B, q ≤ p) {W : ℝ} (hW : 0 ≤ W) :
    let J := normalizedJ (P \ B) W
    let S := LogDP.sieveDensity (P \ B)*unrestrictedIE P B jWeight W
    0 ≤ J-S ∧ J-S ≤ (2/((q:ℝ)-4))*J := by
  dsimp only
  have hK := odd_square_mass B q (by omega) (fun p hp => ⟨hBq p hp,(hP p (hB hp)).1⟩)
  have hqR : (6:ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 2/((q:ℝ)-4) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hp : ∀ p ∈ P \ B, 3 ≤ p := fun p h => by have := (hP p (Finset.mem_sdiff.mp h).1).2; omega
  have hj := fun p h => jWeight_nonneg (hp p h)
  have h := dilation_bounds B (fun p => (jWeight p)^2) (fun p => (p:ℝ)^2)
    (supportSum (P \ B) jWeight) (fun _ _ => sq_nonneg _) (fun p hp => by
      have h5 : (5:ℝ) ≤ p := by exact_mod_cast (hP p (hB hp)).2
      change 1 ≤ (p:ℝ)^2
      nlinarith [sq_nonneg ((p:ℝ)-1)])
    (hK.trans h1) (supportSum_nonneg hj) (fun _ _ hab => supportSum_mono_cutoff hj hab) hW
  rw [unrestrictedIE_square_identity hB (fun p h => (hP p h).1.pos)]
  have hD := (LogDP.sieveDensity_pos hp).le
  have hh := mul_le_mul_of_nonneg_left h.2 hD
  have hl := mul_le_mul_of_nonneg_left h.1 hD
  have hn := (normalizedJ_bounds hp W).1
  have hm := mul_le_mul_of_nonneg_right hK hn
  unfold normalizedJ at hm ⊢
  constructor <;> linarith only [hh,hl,hm]

theorem signed_four_gap {q : ℕ} {W : ℝ} (hq : 19 ≤ q)
    (hW : (q:ℝ) ≤ W) (hcut : W ≤ (q:ℝ)^5) :
    let B := roughPrimes (⌊W⌋₊+1) \ roughPrimes q
    let J := LogDP.normalizedJ (roughPrimes q) W
    let S := LogDP.sieveDensity (roughPrimes q) *
      ∑ D ∈ B.powerset.filter (fun D => D.card < 5),
        (-1 : ℝ)^D.card * (∏ p ∈ D, LogDP.jWeight p) * J0Inclusive (W/(primeProduct D : ℝ))
    0 ≤ J-S ∧ J-S ≤ (2/((q:ℝ)-4))*J := by
  let T := roughPrimes (⌊W⌋₊+1)
  have hnon : 0 ≤ W := (Nat.cast_nonneg _).trans hW
  have hsub : roughPrimes q ⊆ T := by
    intro p hp
    have hm := mem_roughPrimes.mp hp
    apply mem_roughPrimes.mpr
    have hf : q ≤ ⌊W⌋₊ := (Nat.le_floor_iff hnon).mpr hW
    exact ⟨by omega, hm.2⟩
  have hB : ∀ p ∈ T \ roughPrimes q, q ≤ p := by
    intro p hp
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp hp
    have hv := (mem_roughPrimes.mp ht).2
    by_contra! h
    exact hn (mem_roughPrimes.mpr ⟨h,hv⟩)
  have hv : ∀ p ∈ T, p.Prime ∧ 5 ≤ p := fun p hp => ⟨(mem_roughPrimes.mp hp).2.2,(mem_roughPrimes.mp hp).2.1⟩
  have he := normalized_signed_gap (P:=T) (B:=T \ roughPrimes q) Finset.sdiff_subset hv
    (by omega : 6 ≤ q) hB hnon
  dsimp only at he
  rw [unrestrictedIE_eq_signed_J0_of_cover hv Finset.sdiff_subset hnon
      (fun p hp h5 hpW => mem_roughPrimes.mpr ⟨Nat.lt_succ_of_le ((Nat.le_floor_iff hnon).mpr hpW),h5,hp⟩),
    J0Inclusive_weighted_powerset_truncate _ (show (1:ℝ) ≤ q by exact_mod_cast (show 1 ≤ q by omega))
      (fun p hp => by exact_mod_cast hB p hp) (by norm_num : 2 ≤ (5:ℕ)) hcut] at he
  have hdiff : T \ (T \ roughPrimes q) = roughPrimes q := by
    ext p
    simp only [Finset.mem_sdiff]
    constructor
    · tauto
    · intro hp
      exact ⟨hsub hp, fun h => h.2 hp⟩
  rw [hdiff] at he
  exact he



end
end TwinJacobsthal.Pass99
