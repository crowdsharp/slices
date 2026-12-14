import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/- Extension of the modular exclusion proof by ChubbyChaCha, CrowdSharp record 49954. -/
namespace CrowdSharpFermat
private theorem pow_two_succ_of_add_eq_zero {R : Type*} [Ring R] {x : R} {m : ℕ}
    (h : x ^ (2 ^ m) + 1 = 0) : x ^ (2 ^ (m + 1)) = 1 := by
  rw [pow_succ (2 : ℕ), pow_mul, eq_neg_of_add_eq_zero_left h]
  simp

theorem fermat_square_reduction (m p : ℕ) (hp : Nat.Prime p)
    (h : p^2 ∣ 2^(2^m)+1) :
    (2^(m+1) ∣ p-1) ∧ (p^2 ∣ 2^(p-1)-1) := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsmall : p ∣ 2^(2^m)+1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans h
  have hcast : (2 : ZMod p)^(2^m) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      (ZMod.natCast_eq_zero_iff _ _).mpr hsmall
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h2
    rw [h2, zero_pow (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)), zero_add] at hcast
    exact one_ne_zero hcast
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact h2nz (ZMod.natCast_self 2)
  have hP : (2 : ZMod p)^(2^m) = -1 := eq_neg_of_add_eq_zero_left hcast
  have hn : (2 : ZMod p)^(2^m) ≠ 1 := by
    intro hh
    rw [hP, ZMod.neg_one_eq_one_iff] at hh
    exact hh.elim hp.ne_one hp2
  have hOrd : orderOf (2 : ZMod p) = 2^(m+1) :=
    orderOf_eq_prime_pow hn (pow_two_succ_of_add_eq_zero hcast)
  have hd := ZMod.orderOf_dvd_card_sub_one h2nz
  rw [hOrd] at hd
  refine ⟨hd, ?_⟩
  have hcast' : (2 : ZMod (p^2))^(2^m) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      (ZMod.natCast_eq_zero_iff _ _).mpr h
  have h' : (2 : ZMod (p^2))^(p-1) = 1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk, pow_mul, pow_two_succ_of_add_eq_zero hcast', one_pow]
  have hm : 1 ≡ 2^(p-1) [MOD p^2] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using h'.symm
  exact hm.dvd'


private theorem small_fermat_prime (m : ℕ) (hm : m ≤ 4) : Nat.Prime (2^(2^m)+1) := by
  interval_cases m <;> norm_num

private def passes (k : ℕ) : Bool :=
  let p := 64*k+1
  Nat.powMod 2 (p-1) (p^2) != 1 % (p^2)

private def checkedBlock (base : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => passes (base+k) && checkedBlock base k

private theorem checkedBlock_spec {base n k : ℕ} (h : checkedBlock base n = true)
    (hlo : base ≤ k) (hhi : k < base+n) : passes k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkedBlock,Bool.and_eq_true] at h
    by_cases he : k = base+n
    · exact he ▸ h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 4096 in
private theorem block_1 : checkedBlock 1 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_513 : checkedBlock 513 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_1025 : checkedBlock 1025 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_1537 : checkedBlock 1537 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_2049 : checkedBlock 2049 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_2561 : checkedBlock 2561 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_3073 : checkedBlock 3073 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_3585 : checkedBlock 3585 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_4097 : checkedBlock 4097 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_4609 : checkedBlock 4609 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_5121 : checkedBlock 5121 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_5633 : checkedBlock 5633 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_6145 : checkedBlock 6145 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_6657 : checkedBlock 6657 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_7169 : checkedBlock 7169 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_7681 : checkedBlock 7681 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_8193 : checkedBlock 8193 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_8705 : checkedBlock 8705 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_9217 : checkedBlock 9217 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_9729 : checkedBlock 9729 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_10241 : checkedBlock 10241 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_10753 : checkedBlock 10753 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_11265 : checkedBlock 11265 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_11777 : checkedBlock 11777 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_12289 : checkedBlock 12289 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_12801 : checkedBlock 12801 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_13313 : checkedBlock 13313 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_13825 : checkedBlock 13825 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_14337 : checkedBlock 14337 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_14849 : checkedBlock 14849 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_15361 : checkedBlock 15361 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem block_15873 : checkedBlock 15873 511 = true := rfl

private theorem checked_range (k : ℕ) (hk : 1 ≤ k) (hhi : k ≤ 16383) : passes k = true := by
  by_cases h2 : k < 8193
  · by_cases h4 : k < 4097
    · by_cases h6 : k < 2049
      · by_cases h8 : k < 1025
        · by_cases h10 : k < 513
          · exact checkedBlock_spec block_1 (by omega) (by omega)
          · exact checkedBlock_spec block_513 (by omega) (by omega)
        · by_cases h10 : k < 1537
          · exact checkedBlock_spec block_1025 (by omega) (by omega)
          · exact checkedBlock_spec block_1537 (by omega) (by omega)
      · by_cases h8 : k < 3073
        · by_cases h10 : k < 2561
          · exact checkedBlock_spec block_2049 (by omega) (by omega)
          · exact checkedBlock_spec block_2561 (by omega) (by omega)
        · by_cases h10 : k < 3585
          · exact checkedBlock_spec block_3073 (by omega) (by omega)
          · exact checkedBlock_spec block_3585 (by omega) (by omega)
    · by_cases h6 : k < 6145
      · by_cases h8 : k < 5121
        · by_cases h10 : k < 4609
          · exact checkedBlock_spec block_4097 (by omega) (by omega)
          · exact checkedBlock_spec block_4609 (by omega) (by omega)
        · by_cases h10 : k < 5633
          · exact checkedBlock_spec block_5121 (by omega) (by omega)
          · exact checkedBlock_spec block_5633 (by omega) (by omega)
      · by_cases h8 : k < 7169
        · by_cases h10 : k < 6657
          · exact checkedBlock_spec block_6145 (by omega) (by omega)
          · exact checkedBlock_spec block_6657 (by omega) (by omega)
        · by_cases h10 : k < 7681
          · exact checkedBlock_spec block_7169 (by omega) (by omega)
          · exact checkedBlock_spec block_7681 (by omega) (by omega)
  · by_cases h4 : k < 12289
    · by_cases h6 : k < 10241
      · by_cases h8 : k < 9217
        · by_cases h10 : k < 8705
          · exact checkedBlock_spec block_8193 (by omega) (by omega)
          · exact checkedBlock_spec block_8705 (by omega) (by omega)
        · by_cases h10 : k < 9729
          · exact checkedBlock_spec block_9217 (by omega) (by omega)
          · exact checkedBlock_spec block_9729 (by omega) (by omega)
      · by_cases h8 : k < 11265
        · by_cases h10 : k < 10753
          · exact checkedBlock_spec block_10241 (by omega) (by omega)
          · exact checkedBlock_spec block_10753 (by omega) (by omega)
        · by_cases h10 : k < 11777
          · exact checkedBlock_spec block_11265 (by omega) (by omega)
          · exact checkedBlock_spec block_11777 (by omega) (by omega)
    · by_cases h6 : k < 14337
      · by_cases h8 : k < 13313
        · by_cases h10 : k < 12801
          · exact checkedBlock_spec block_12289 (by omega) (by omega)
          · exact checkedBlock_spec block_12801 (by omega) (by omega)
        · by_cases h10 : k < 13825
          · exact checkedBlock_spec block_13313 (by omega) (by omega)
          · exact checkedBlock_spec block_13825 (by omega) (by omega)
      · by_cases h8 : k < 15361
        · by_cases h10 : k < 14849
          · exact checkedBlock_spec block_14337 (by omega) (by omega)
          · exact checkedBlock_spec block_14849 (by omega) (by omega)
        · by_cases h10 : k < 15873
          · exact checkedBlock_spec block_15361 (by omega) (by omega)
          · exact checkedBlock_spec block_15873 (by omega) (by omega)


set_option maxRecDepth 4096 in
private theorem new_block_16384 : checkedBlock 16384 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_16896 : checkedBlock 16896 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_17408 : checkedBlock 17408 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_17920 : checkedBlock 17920 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_18432 : checkedBlock 18432 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_18944 : checkedBlock 18944 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_19456 : checkedBlock 19456 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_19968 : checkedBlock 19968 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_20480 : checkedBlock 20480 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_20992 : checkedBlock 20992 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_21504 : checkedBlock 21504 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_22016 : checkedBlock 22016 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_22528 : checkedBlock 22528 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_23040 : checkedBlock 23040 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_23552 : checkedBlock 23552 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_24064 : checkedBlock 24064 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_24576 : checkedBlock 24576 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_25088 : checkedBlock 25088 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_25600 : checkedBlock 25600 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_26112 : checkedBlock 26112 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_26624 : checkedBlock 26624 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_27136 : checkedBlock 27136 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_27648 : checkedBlock 27648 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_28160 : checkedBlock 28160 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_28672 : checkedBlock 28672 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_29184 : checkedBlock 29184 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_29696 : checkedBlock 29696 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_30208 : checkedBlock 30208 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_30720 : checkedBlock 30720 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_31232 : checkedBlock 31232 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_31744 : checkedBlock 31744 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_32256 : checkedBlock 32256 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_32768 : checkedBlock 32768 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_33280 : checkedBlock 33280 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_33792 : checkedBlock 33792 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_34304 : checkedBlock 34304 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_34816 : checkedBlock 34816 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_35328 : checkedBlock 35328 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_35840 : checkedBlock 35840 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_36352 : checkedBlock 36352 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_36864 : checkedBlock 36864 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_37376 : checkedBlock 37376 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_37888 : checkedBlock 37888 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_38400 : checkedBlock 38400 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_38912 : checkedBlock 38912 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_39424 : checkedBlock 39424 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_39936 : checkedBlock 39936 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_40448 : checkedBlock 40448 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_40960 : checkedBlock 40960 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_41472 : checkedBlock 41472 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_41984 : checkedBlock 41984 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_42496 : checkedBlock 42496 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_43008 : checkedBlock 43008 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_43520 : checkedBlock 43520 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_44032 : checkedBlock 44032 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_44544 : checkedBlock 44544 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_45056 : checkedBlock 45056 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_45568 : checkedBlock 45568 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_46080 : checkedBlock 46080 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_46592 : checkedBlock 46592 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_47104 : checkedBlock 47104 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_47616 : checkedBlock 47616 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_48128 : checkedBlock 48128 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_48640 : checkedBlock 48640 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_49152 : checkedBlock 49152 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_49664 : checkedBlock 49664 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_50176 : checkedBlock 50176 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_50688 : checkedBlock 50688 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_51200 : checkedBlock 51200 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_51712 : checkedBlock 51712 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_52224 : checkedBlock 52224 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_52736 : checkedBlock 52736 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_53248 : checkedBlock 53248 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_53760 : checkedBlock 53760 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_54272 : checkedBlock 54272 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_54784 : checkedBlock 54784 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_55296 : checkedBlock 55296 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_55808 : checkedBlock 55808 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_56320 : checkedBlock 56320 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_56832 : checkedBlock 56832 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_57344 : checkedBlock 57344 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_57856 : checkedBlock 57856 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_58368 : checkedBlock 58368 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_58880 : checkedBlock 58880 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_59392 : checkedBlock 59392 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_59904 : checkedBlock 59904 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_60416 : checkedBlock 60416 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_60928 : checkedBlock 60928 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_61440 : checkedBlock 61440 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_61952 : checkedBlock 61952 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_62464 : checkedBlock 62464 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_62976 : checkedBlock 62976 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_63488 : checkedBlock 63488 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_64000 : checkedBlock 64000 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_64512 : checkedBlock 64512 512 = true := rfl

set_option maxRecDepth 4096 in
private theorem new_block_65024 : checkedBlock 65024 512 = true := rfl

set_option maxHeartbeats 400000 in
private theorem checked_extended (k : ℕ) (hk : 16384 ≤ k) (hhi : k ≤ 65535) : passes k = true := by
  by_cases h0 : k < 40960
  · by_cases h1 : k < 28672
    · by_cases h2 : k < 22528
      · by_cases h3 : k < 19456
        · by_cases h4 : k < 17920
          · by_cases h5 : k < 16896
            · exact checkedBlock_spec new_block_16384 (by omega) (by omega)
            · by_cases h6 : k < 17408
              · exact checkedBlock_spec new_block_16896 (by omega) (by omega)
              · exact checkedBlock_spec new_block_17408 (by omega) (by omega)
          · by_cases h5 : k < 18432
            · exact checkedBlock_spec new_block_17920 (by omega) (by omega)
            · by_cases h6 : k < 18944
              · exact checkedBlock_spec new_block_18432 (by omega) (by omega)
              · exact checkedBlock_spec new_block_18944 (by omega) (by omega)
        · by_cases h4 : k < 20992
          · by_cases h5 : k < 19968
            · exact checkedBlock_spec new_block_19456 (by omega) (by omega)
            · by_cases h6 : k < 20480
              · exact checkedBlock_spec new_block_19968 (by omega) (by omega)
              · exact checkedBlock_spec new_block_20480 (by omega) (by omega)
          · by_cases h5 : k < 21504
            · exact checkedBlock_spec new_block_20992 (by omega) (by omega)
            · by_cases h6 : k < 22016
              · exact checkedBlock_spec new_block_21504 (by omega) (by omega)
              · exact checkedBlock_spec new_block_22016 (by omega) (by omega)
      · by_cases h3 : k < 25600
        · by_cases h4 : k < 24064
          · by_cases h5 : k < 23040
            · exact checkedBlock_spec new_block_22528 (by omega) (by omega)
            · by_cases h6 : k < 23552
              · exact checkedBlock_spec new_block_23040 (by omega) (by omega)
              · exact checkedBlock_spec new_block_23552 (by omega) (by omega)
          · by_cases h5 : k < 24576
            · exact checkedBlock_spec new_block_24064 (by omega) (by omega)
            · by_cases h6 : k < 25088
              · exact checkedBlock_spec new_block_24576 (by omega) (by omega)
              · exact checkedBlock_spec new_block_25088 (by omega) (by omega)
        · by_cases h4 : k < 27136
          · by_cases h5 : k < 26112
            · exact checkedBlock_spec new_block_25600 (by omega) (by omega)
            · by_cases h6 : k < 26624
              · exact checkedBlock_spec new_block_26112 (by omega) (by omega)
              · exact checkedBlock_spec new_block_26624 (by omega) (by omega)
          · by_cases h5 : k < 27648
            · exact checkedBlock_spec new_block_27136 (by omega) (by omega)
            · by_cases h6 : k < 28160
              · exact checkedBlock_spec new_block_27648 (by omega) (by omega)
              · exact checkedBlock_spec new_block_28160 (by omega) (by omega)
    · by_cases h2 : k < 34816
      · by_cases h3 : k < 31744
        · by_cases h4 : k < 30208
          · by_cases h5 : k < 29184
            · exact checkedBlock_spec new_block_28672 (by omega) (by omega)
            · by_cases h6 : k < 29696
              · exact checkedBlock_spec new_block_29184 (by omega) (by omega)
              · exact checkedBlock_spec new_block_29696 (by omega) (by omega)
          · by_cases h5 : k < 30720
            · exact checkedBlock_spec new_block_30208 (by omega) (by omega)
            · by_cases h6 : k < 31232
              · exact checkedBlock_spec new_block_30720 (by omega) (by omega)
              · exact checkedBlock_spec new_block_31232 (by omega) (by omega)
        · by_cases h4 : k < 33280
          · by_cases h5 : k < 32256
            · exact checkedBlock_spec new_block_31744 (by omega) (by omega)
            · by_cases h6 : k < 32768
              · exact checkedBlock_spec new_block_32256 (by omega) (by omega)
              · exact checkedBlock_spec new_block_32768 (by omega) (by omega)
          · by_cases h5 : k < 33792
            · exact checkedBlock_spec new_block_33280 (by omega) (by omega)
            · by_cases h6 : k < 34304
              · exact checkedBlock_spec new_block_33792 (by omega) (by omega)
              · exact checkedBlock_spec new_block_34304 (by omega) (by omega)
      · by_cases h3 : k < 37888
        · by_cases h4 : k < 36352
          · by_cases h5 : k < 35328
            · exact checkedBlock_spec new_block_34816 (by omega) (by omega)
            · by_cases h6 : k < 35840
              · exact checkedBlock_spec new_block_35328 (by omega) (by omega)
              · exact checkedBlock_spec new_block_35840 (by omega) (by omega)
          · by_cases h5 : k < 36864
            · exact checkedBlock_spec new_block_36352 (by omega) (by omega)
            · by_cases h6 : k < 37376
              · exact checkedBlock_spec new_block_36864 (by omega) (by omega)
              · exact checkedBlock_spec new_block_37376 (by omega) (by omega)
        · by_cases h4 : k < 39424
          · by_cases h5 : k < 38400
            · exact checkedBlock_spec new_block_37888 (by omega) (by omega)
            · by_cases h6 : k < 38912
              · exact checkedBlock_spec new_block_38400 (by omega) (by omega)
              · exact checkedBlock_spec new_block_38912 (by omega) (by omega)
          · by_cases h5 : k < 39936
            · exact checkedBlock_spec new_block_39424 (by omega) (by omega)
            · by_cases h6 : k < 40448
              · exact checkedBlock_spec new_block_39936 (by omega) (by omega)
              · exact checkedBlock_spec new_block_40448 (by omega) (by omega)
  · by_cases h1 : k < 53248
    · by_cases h2 : k < 47104
      · by_cases h3 : k < 44032
        · by_cases h4 : k < 42496
          · by_cases h5 : k < 41472
            · exact checkedBlock_spec new_block_40960 (by omega) (by omega)
            · by_cases h6 : k < 41984
              · exact checkedBlock_spec new_block_41472 (by omega) (by omega)
              · exact checkedBlock_spec new_block_41984 (by omega) (by omega)
          · by_cases h5 : k < 43008
            · exact checkedBlock_spec new_block_42496 (by omega) (by omega)
            · by_cases h6 : k < 43520
              · exact checkedBlock_spec new_block_43008 (by omega) (by omega)
              · exact checkedBlock_spec new_block_43520 (by omega) (by omega)
        · by_cases h4 : k < 45568
          · by_cases h5 : k < 44544
            · exact checkedBlock_spec new_block_44032 (by omega) (by omega)
            · by_cases h6 : k < 45056
              · exact checkedBlock_spec new_block_44544 (by omega) (by omega)
              · exact checkedBlock_spec new_block_45056 (by omega) (by omega)
          · by_cases h5 : k < 46080
            · exact checkedBlock_spec new_block_45568 (by omega) (by omega)
            · by_cases h6 : k < 46592
              · exact checkedBlock_spec new_block_46080 (by omega) (by omega)
              · exact checkedBlock_spec new_block_46592 (by omega) (by omega)
      · by_cases h3 : k < 50176
        · by_cases h4 : k < 48640
          · by_cases h5 : k < 47616
            · exact checkedBlock_spec new_block_47104 (by omega) (by omega)
            · by_cases h6 : k < 48128
              · exact checkedBlock_spec new_block_47616 (by omega) (by omega)
              · exact checkedBlock_spec new_block_48128 (by omega) (by omega)
          · by_cases h5 : k < 49152
            · exact checkedBlock_spec new_block_48640 (by omega) (by omega)
            · by_cases h6 : k < 49664
              · exact checkedBlock_spec new_block_49152 (by omega) (by omega)
              · exact checkedBlock_spec new_block_49664 (by omega) (by omega)
        · by_cases h4 : k < 51712
          · by_cases h5 : k < 50688
            · exact checkedBlock_spec new_block_50176 (by omega) (by omega)
            · by_cases h6 : k < 51200
              · exact checkedBlock_spec new_block_50688 (by omega) (by omega)
              · exact checkedBlock_spec new_block_51200 (by omega) (by omega)
          · by_cases h5 : k < 52224
            · exact checkedBlock_spec new_block_51712 (by omega) (by omega)
            · by_cases h6 : k < 52736
              · exact checkedBlock_spec new_block_52224 (by omega) (by omega)
              · exact checkedBlock_spec new_block_52736 (by omega) (by omega)
    · by_cases h2 : k < 59392
      · by_cases h3 : k < 56320
        · by_cases h4 : k < 54784
          · by_cases h5 : k < 53760
            · exact checkedBlock_spec new_block_53248 (by omega) (by omega)
            · by_cases h6 : k < 54272
              · exact checkedBlock_spec new_block_53760 (by omega) (by omega)
              · exact checkedBlock_spec new_block_54272 (by omega) (by omega)
          · by_cases h5 : k < 55296
            · exact checkedBlock_spec new_block_54784 (by omega) (by omega)
            · by_cases h6 : k < 55808
              · exact checkedBlock_spec new_block_55296 (by omega) (by omega)
              · exact checkedBlock_spec new_block_55808 (by omega) (by omega)
        · by_cases h4 : k < 57856
          · by_cases h5 : k < 56832
            · exact checkedBlock_spec new_block_56320 (by omega) (by omega)
            · by_cases h6 : k < 57344
              · exact checkedBlock_spec new_block_56832 (by omega) (by omega)
              · exact checkedBlock_spec new_block_57344 (by omega) (by omega)
          · by_cases h5 : k < 58368
            · exact checkedBlock_spec new_block_57856 (by omega) (by omega)
            · by_cases h6 : k < 58880
              · exact checkedBlock_spec new_block_58368 (by omega) (by omega)
              · exact checkedBlock_spec new_block_58880 (by omega) (by omega)
      · by_cases h3 : k < 62464
        · by_cases h4 : k < 60928
          · by_cases h5 : k < 59904
            · exact checkedBlock_spec new_block_59392 (by omega) (by omega)
            · by_cases h6 : k < 60416
              · exact checkedBlock_spec new_block_59904 (by omega) (by omega)
              · exact checkedBlock_spec new_block_60416 (by omega) (by omega)
          · by_cases h5 : k < 61440
            · exact checkedBlock_spec new_block_60928 (by omega) (by omega)
            · by_cases h6 : k < 61952
              · exact checkedBlock_spec new_block_61440 (by omega) (by omega)
              · exact checkedBlock_spec new_block_61952 (by omega) (by omega)
        · by_cases h4 : k < 64000
          · by_cases h5 : k < 62976
            · exact checkedBlock_spec new_block_62464 (by omega) (by omega)
            · by_cases h6 : k < 63488
              · exact checkedBlock_spec new_block_62976 (by omega) (by omega)
              · exact checkedBlock_spec new_block_63488 (by omega) (by omega)
          · by_cases h5 : k < 64512
            · exact checkedBlock_spec new_block_64000 (by omega) (by omega)
            · by_cases h6 : k < 65024
              · exact checkedBlock_spec new_block_64512 (by omega) (by omega)
              · exact checkedBlock_spec new_block_65024 (by omega) (by omega)

theorem checked_through_4m (k : ℕ) (hk : 1 ≤ k) (hhi : k ≤ 65535) : passes k = true := by
  by_cases h : k ≤ 16383
  · exact checked_range k hk h
  · exact checked_extended k (by omega) hhi

end CrowdSharpFermat

namespace SharpBounds

/-- Open-Problem Frontier Constant — All-m Fermat Square-Divisor Prime Floor (Neither 1093 nor 3511 Divides ANY F_m, Lifting Minimum Possible Square Divisor Prime p ≥ C) (`fermat-squarefree-wieferich-exclusion-bound`):
    Prime bound C such that for EVERY m in N and every prime p <= C, p^2 does not divide 2^(2^m) + 1. -/
def FermatSquarefreeWieferichExclusionBound (C : ℝ) : Prop :=
  ∀ (m p : ℕ), Nat.Prime p → (p : ℝ) ≤ C → ¬ ((p ^ 2) ∣ (2 ^ (2 ^ m) + 1))

end SharpBounds

namespace SharpBounds

theorem target_bound : FermatSquarefreeWieferichExclusionBound (4194304) := by
  intro m p hp hpC h
  have hbound : p ≤ 4194304 := by exact_mod_cast hpC
  have noPrimeSquare (q : ℕ) (hq : Nat.Prime q) : ¬ p^2 ∣ q := by
    intro hh
    have hd : p ∣ p^2 := by simpa [pow_two] using dvd_mul_right p p
    have he := hq.eq_one_or_self_of_dvd p (hd.trans hh)
    rcases he with he | he
    · exact hp.ne_one he
    · subst p
      have hq2 := hq.two_le
      have hlt : q < q^2 := by nlinarith only [hq2, Nat.mul_le_mul_left q hq2]
      exact (Nat.not_dvd_of_pos_of_lt hq.pos hlt) hh
  by_cases hm : m ≤ 4
  · exact noPrimeSquare _ (CrowdSharpFermat.small_fermat_prime m hm) h
  obtain ⟨hord,hw⟩ := CrowdSharpFermat.fermat_square_reduction m p hp h
  have h64 : (64 : ℕ) ∣ p-1 := (pow_dvd_pow 2 (show 6 ≤ m+1 by omega)).trans hord
  obtain ⟨k,hk⟩ := h64
  have hpp : p = 64*k+1 := by have := hp.two_le; omega
  have hk1 : 1 ≤ k := by have := hp.two_le; omega
  have hkhi : k ≤ 65535 := by omega
  have pass := CrowdSharpFermat.checked_through_4m k hk1 hkhi
  have hm' : 1 ≡ 2^(p-1) [MOD p^2] := Nat.modEq_of_dvd' (Nat.one_le_pow _ 2 (by decide)) hw
  have hpm : Nat.powMod 2 (p-1) (p^2) = 1 % (p^2) := by
    rw [Nat.powMod_def]
    exact hm'.symm
  simp only [CrowdSharpFermat.passes, ← hpp, hpm, bne_self_eq_false, Bool.false_eq_true] at pass

end SharpBounds

#print axioms SharpBounds.target_bound
