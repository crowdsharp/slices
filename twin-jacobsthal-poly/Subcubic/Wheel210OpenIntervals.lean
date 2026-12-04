import Subcubic.Wheel210Certificates

namespace Subcubic.Wheel210
open Finset

def coprimesLE (Q N : ℕ) : Finset ℕ :=
  ((range N).filter (fun i => (i + 1).Coprime Q)).image (fun i => i + 1)

theorem mem_coprimesLE {Q N n : ℕ} :
    n ∈ coprimesLE Q N ↔ 0 < n ∧ n ≤ N ∧ n.Coprime Q := by
  simp only [coprimesLE, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨i, ⟨hi, hc⟩, rfl⟩
    exact ⟨by omega, by omega, hc⟩
  · rintro ⟨hn, hN, hc⟩
    refine ⟨n - 1, ⟨by omega, ?_⟩, by omega⟩
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hc

theorem coprimesLE_card (Q N : ℕ) : ((coprimesLE Q N).card : ℤ) = prefixCount Q N := by
  rw [coprimesLE, card_image_of_injective _ (by intro a b h; dsimp only at h; omega)]
  simp only [prefixCount, unitIndicator, sum_boole]

/-- The manuscript uses open endpoints. In particular, a coprime integer
right endpoint is excluded; the half-open companion theorem is insufficient. -/
noncomputable def openInterval (Q : ℕ) (A B : ℝ) : Finset ℕ :=
  coprimesLE Q (⌈B⌉₊-1) \ coprimesLE Q ⌊A⌋₊

theorem mem_openInterval {Q n : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    n ∈ openInterval Q A B ↔ A < (n : ℝ) ∧ (n : ℝ) < B ∧ n.Coprime Q := by
  have hc : 0 < ⌈B⌉₊ := Nat.ceil_pos.mpr hB
  simp only [openInterval, mem_sdiff, mem_coprimesLE]
  constructor
  · rintro ⟨⟨hn,hu,hcop⟩,hnot⟩
    have hl : ⌊A⌋₊ < n := by
      by_contra h
      exact hnot ⟨hn,by omega,hcop⟩
    exact ⟨(Nat.floor_lt hA).mp hl, Nat.lt_ceil.mp (by omega), hcop⟩
  · rintro ⟨hl,hu,hcop⟩
    have hn : 0 < n := by exact_mod_cast hA.trans_lt hl
    have huc : n < ⌈B⌉₊ := Nat.lt_ceil.mpr hu
    refine ⟨⟨hn,by omega,hcop⟩,?_⟩
    rintro ⟨_,hN,_⟩
    have := (Nat.floor_lt hA).mpr hl
    omega

theorem openInterval_card {Q : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hab : A < B) :
    ((openInterval Q A B).card : ℝ) =
      (prefixCount Q (⌈B⌉₊-1) : ℝ) - realCount Q A := by
  have hfc : ⌊A⌋₊ < ⌈B⌉₊ := Nat.lt_ceil.mpr ((Nat.floor_le hA).trans_lt hab)
  have hs : coprimesLE Q ⌊A⌋₊ ⊆ coprimesLE Q (⌈B⌉₊-1) := by
    intro n hn
    obtain ⟨hn0,hle,hc⟩ := mem_coprimesLE.mp hn
    exact mem_coprimesLE.mpr ⟨hn0,by omega,hc⟩
  have hcard : ((openInterval Q A B).card : ℤ) =
      prefixCount Q (⌈B⌉₊-1)-prefixCount Q ⌊A⌋₊ := by
    rw [openInterval, card_sdiff hs, Nat.cast_sub (card_le_card hs),
      coprimesLE_card, coprimesLE_card]
  unfold realCount
  exact_mod_cast hcard

theorem strict_prefix_error_210 {B : ℝ} (hB : 0 < B) :
    -(53 : ℝ)/35 ≤ (prefixCount 210 (⌈B⌉₊-1) : ℝ)-(8/35)*B ∧
      (prefixCount 210 (⌈B⌉₊-1) : ℝ)-(8/35)*B < (53 : ℝ)/35 := by
  let N := ⌈B⌉₊-1
  have hc : 0 < ⌈B⌉₊ := Nat.ceil_pos.mpr hB
  have hn : (N : ℝ) < B := Nat.lt_ceil.mp (by dsimp [N]; omega)
  have hn1 : B ≤ (N : ℝ)+1 := by
    have h : N+1=⌈B⌉₊ := by dsimp [N]; omega
    have hle := Nat.le_ceil B
    rw [← h, Nat.cast_add, Nat.cast_one] at hle
    exact hle
  have hb := scaledError_bounds_of_finite (by norm_num : 0<210) residues_210 N
  have hlo : (-270 : ℝ) ≤ (scaledError 210 N : ℝ) := by exact_mod_cast hb.1
  have hhi : (scaledError 210 N : ℝ) ≤ (318 : ℝ) := by exact_mod_cast hb.2
  simp only [scaledError, mass_210] at hlo hhi
  push_cast at hlo hhi
  change -(53 : ℝ)/35 ≤ (prefixCount 210 N : ℝ)-(8/35)*B ∧
    (prefixCount 210 N : ℝ)-(8/35)*B < (53 : ℝ)/35
  constructor <;> linarith

/-- Lemma 4.8(a), for the nonnegative quotient intervals used by the sieve.
The weak bound is intentional: the right endpoint is genuinely open. -/
theorem open_interval_discrepancy_210 {A B : ℝ} (hA : 0 ≤ A) (hab : A < B) :
    |((openInterval 210 A B).card : ℝ)-(8/35)*(B-A)| ≤ (106 : ℝ)/35 := by
  rw [openInterval_card hA hab, abs_le]
  have hl := realError_210_bounds hA
  have hu := strict_prefix_error_210 (hA.trans_lt hab)
  simp only [realError,density_210] at hl
  constructor <;> linarith

theorem open_multiple_filter_eq_image {Q L : ℕ} (hL : 0 < L) (hcop : L.Coprime Q)
    {A B : ℝ} (hA : 0 ≤ A) (hab : A < B) :
    (openInterval Q A B).filter (fun n => L ∣ n) =
      (openInterval Q (A/L) (B/L)).image (fun n => L*n) := by
  have hLr : (0 : ℝ) < L := by positivity
  have hB : 0 < B := hA.trans_lt hab
  have hA' : 0 ≤ A/(L : ℝ) := div_nonneg hA hLr.le
  have hB' : 0 < B/(L : ℝ) := div_pos hB hLr
  ext n
  rw [mem_filter,mem_openInterval hA hB,mem_image]
  constructor
  · rintro ⟨⟨hl,hu,hc⟩,⟨m,rfl⟩⟩
    refine ⟨m,?_,rfl⟩
    rw [mem_openInterval hA' hB']
    refine ⟨(div_lt_iff₀ hLr).mpr ?_,(lt_div_iff₀ hLr).mpr ?_,
      (Nat.coprime_mul_iff_left.mp hc).2⟩ <;> push_cast at * <;> nlinarith
  · rintro ⟨m,hm,rfl⟩
    obtain ⟨hl,hu,hc⟩ := (mem_openInterval hA' hB').mp hm
    refine ⟨⟨?_,?_,Nat.coprime_mul_iff_left.mpr ⟨hcop,hc⟩⟩,dvd_mul_right L m⟩
    · have := (div_lt_iff₀ hLr).mp hl
      push_cast
      nlinarith
    · have := (lt_div_iff₀ hLr).mp hu
      push_cast
      nlinarith

theorem open_multiple_discrepancy_210 {L : ℕ} (hL : 0 < L) (hcop : L.Coprime 210)
    {A B : ℝ} (hA : 0 ≤ A) (hab : A < B) :
    |(((openInterval 210 A B).filter (fun n => L ∣ n)).card : ℝ)-
      (8/35)*(B-A)/L| ≤ (106 : ℝ)/35 := by
  rw [open_multiple_filter_eq_image hL hcop hA hab,
    card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel hL h)]
  have h := open_interval_discrepancy_210 (div_nonneg hA (Nat.cast_nonneg L))
    ((div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ)<L)).mpr hab)
  convert h using 1 <;> congr 1 <;> ring

end Subcubic.Wheel210

