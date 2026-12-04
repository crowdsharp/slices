import Pass111.StrikeMask
import Pass115.MaskRaw
import Oppermann.PublishedSieveInputs

namespace TwinJacobsthal.Pass210
open scoped BigOperators
open Subcubic.Pass111 Oppermann

/-- Count the unset bits in a word of width `8 * 2^depth` by splitting
the word in halves before counting the individual bytes. -/
noncomputable def packedCount : ℕ → ℕ → ℕ
  | 0, word => Subcubic.Mask115.byteZeros (word % 256)
  | depth+1, word =>
      let width := 8 * 2^depth
      packedCount depth (word % 2^width) + packedCount depth (word >>> width)

/-- Trial divisors up to the specified square-root bound. -/
noncomputable def trialDivisors (limit : ℕ) : List ℕ :=
  (List.range limit).filter Subcubic.Pass108.checkPrime

/-- The input width is `8 * 2^depth`. All offsets are relative to `a`. -/
noncomputable def packedPrimeCount (a depth : ℕ) (divisors : List ℕ) : ℕ :=
  packedCount depth (Subcubic.Mask115.composite a (8 * 2^depth) divisors)

private noncomputable def survivors (word width : ℕ) : ℕ :=
  ∑ i ∈ Finset.range width, if word.testBit i then 0 else 1

private theorem certified_byte : ∀ t : Fin 256,
    Subcubic.Mask115.byteZeros t = survivors t 8 := by decide +kernel

private theorem packed_count_eq (depth word : ℕ) :
    packedCount depth word = survivors word (8 * 2^depth) := by
  induction depth generalizing word with
  | zero =>
    simp only [packedCount,pow_zero,mul_one]
    rw [certified_byte ⟨word%256,Nat.mod_lt _ (by decide)⟩]
    unfold survivors
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    change (if (word%2^8).testBit i then 0 else 1) = _
    rw [Nat.testBit_mod_two_pow]
    simp [h]
  | succ depth ih =>
    let width := 8 * 2^depth
    have hWidth : 8 * 2^(depth+1) = width + width := by simp only [width,pow_succ]; ring
    rw [packedCount,ih,ih,hWidth]
    unfold survivors
    rw [Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [Nat.testBit_mod_two_pow]
      simp [h]
    · simp only [Nat.testBit_shiftRight,width]

private theorem mem_trial_divisors {limit p : ℕ} (hlimit : limit≤448^2) :
    p ∈ trialDivisors limit ↔ p<limit ∧ p.Prime := by
  simp only [trialDivisors,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨h,Subcubic.Pass108.checkPrime_sound hp⟩
  · rintro ⟨h,hp⟩
    exact ⟨h,(Subcubic.Pass110.checkPrime_complete (by omega)).mpr hp⟩

private theorem composite_bits {a w i : ℕ} (hi : i<w) (ps : List ℕ)
    (hpos : ∀ p ∈ ps,0<p) :
    (Subcubic.Mask115.composite a w ps).testBit i = true ↔ ∃ p ∈ ps,p ∣ a+i := by
  induction ps with
  | nil => simp [Subcubic.Mask115.composite]
  | cons p ps ih =>
    rw [Subcubic.Mask115.composite,Nat.testBit_or,Bool.or_eq_true]
    have he : (Subcubic.Mask115.mask a w p).testBit i = true ↔ p ∣ a+i :=
      strike_bits (hpos _ (by simp)) hi
    rw [he,ih (fun q hq => hpos q (by simp [hq]))]
    simp

private theorem certified_word {a w i limit : ℕ} (ha : 2≤a) (hl : limit≤a)
    (hlimit : limit≤448^2) (hw : a+w≤limit^2) (hi : i<w) :
    (Subcubic.Mask115.composite a w (trialDivisors limit)).testBit i = false ↔ (a+i).Prime := by
  rw [Bool.eq_false_iff,ne_eq,composite_bits hi (trialDivisors limit)
    (fun _ h => ((mem_trial_divisors hlimit).mp h).2.pos)]
  constructor
  · intro h
    by_contra hnot
    have hsq := Nat.minFac_sq_le_self (by omega : 0<a+i) hnot
    have hb : (a+i).minFac<limit := by
      apply lt_of_not_ge
      intro hge
      have hx := Nat.pow_le_pow_left hge 2
      have hlt : a+i<limit^2 := by omega
      exact (not_lt_of_ge (hx.trans hsq)) hlt
    exact h ⟨_,(mem_trial_divisors hlimit).mpr ⟨hb,Nat.minFac_prime (by omega)⟩,
      Nat.minFac_dvd _⟩
  · rintro hp ⟨p,hp',hd⟩
    obtain ⟨hpL,hprime⟩ := (mem_trial_divisors hlimit).mp hp'
    rcases hp.eq_one_or_self_of_dvd p hd with h|h
    · exact hprime.ne_one h
    · omega

private theorem offset_card (a w : ℕ) : (primeWindow (a:ℝ) ((a+w:ℕ):ℝ)).card =
    ((Finset.range w).filter fun i => (a+i).Prime).card := by
  let P := (Finset.range w).filter (fun i => (a+i).Prime)
  have h : primeWindow (a:ℝ) ((a+w:ℕ):ℝ) = P.image (a+·) := by
    ext p
    simp only [mem_primeWindow,Nat.cast_le,Nat.cast_lt,Finset.mem_image,P,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨hp,hl,hu⟩
      refine ⟨p-a,⟨by omega,?_⟩,by omega⟩
      rwa [Nat.add_sub_of_le hl]
    · rintro ⟨i,⟨hi,hp⟩,rfl⟩
      exact ⟨hp,by omega,by omega⟩
  rw [h,Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]

/-- The packed count is the exact number of primes in the corresponding
half-open interval. The supplied trial bound need only cover its square root. -/
theorem packed_prime_count_eq {a depth limit : ℕ} (ha : 2≤a) (hl : limit≤a)
    (hlimit : limit≤448^2) (hw : a+8*2^depth≤limit^2) :
    (primeWindow (a:ℝ) ((a+8*2^depth:ℕ):ℝ)).card =
      packedPrimeCount a depth (trialDivisors limit) := by
  rw [offset_card,packedPrimeCount,packed_count_eq]
  let P := (Finset.range (8*2^depth)).filter (fun i => (a+i).Prime)
  change P.card = _
  unfold survivors
  rw [show P.card = ∑ _i ∈ P, (1:ℕ) by simp,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have hs := certified_word ha hl hlimit hw (Finset.mem_range.mp hi)
  cases he : (Subcubic.Mask115.composite a (8*2^depth) (trialDivisors limit)).testBit i with
  | false => simp [hs.mp he]
  | true =>
    have hn : ¬(a+i).Prime := fun hp => by simpa [he] using hs.mpr hp
    simp [hn]

end TwinJacobsthal.Pass210
