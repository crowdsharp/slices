import AgohGiugaDag.Specs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace AgohGiugaDag.GiugaCompositeShard2000

open AgohGiugaDag.Specs
open scoped BigOperators

private theorem block_sum (p m e : ℕ) :
    (∑ k ∈ Finset.range (m*p), (k : ZMod p)^e) =
      (m : ZMod p) * ∑ k ∈ Finset.range p, (k : ZMod p)^e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add]

private theorem field_sum (p e : ℕ) [Fact p.Prime] (he : e ≠ 0) :
    (∑ x : ZMod p, x^e) = if p - 1 ∣ e then -1 else 0 := by
  classical
  let embedding : (ZMod p)ˣ ↪ ZMod p := ⟨fun x => x, Units.val_injective⟩
  have hMap : Finset.univ.map embedding = Finset.univ \ ({0} : Finset (ZMod p)) := by
    ext x
    simpa only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_sdiff, Finset.mem_singleton, embedding] using! (isUnit_iff_ne_zero (a := x))
  calc
    (∑ x : ZMod p, x^e) = ∑ x ∈ Finset.univ \ ({0} : Finset (ZMod p)), x^e := by
      rw [← Finset.sum_sdiff ({0} : Finset (ZMod p)).subset_univ,
        Finset.sum_singleton, zero_pow he, add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x^e : ZMod p) := by
      simp [embedding, ← hMap, Finset.sum_map]
    _ = _ := by rw [FiniteField.sum_pow_units,ZMod.card]

private theorem residues_sum (p e : ℕ) [Fact p.Prime] :
    (∑ i ∈ Finset.range p, (i : ZMod p)^e) = ∑ x : ZMod p, x^e := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
  intro i
  have h : (i.val : ZMod p) = ZMod.finEquiv p i := by
    cases p with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ p =>
      apply Fin.ext
      show ((i.val : ZMod (p + 1))).val = i.val
      exact ZMod.val_natCast_of_lt i.isLt
  rw [h]
  rfl

private theorem giuga_necessary {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hd : p ∣ n) (h : IsGiugaMatch n) : (p-1) ∣ (n-1) ∧ (n/p)%p = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have he : n-1 ≠ 0 := by omega
  have hN : n ∣ (∑ k ∈ Finset.Icc 1 (n-1), k^(n-1)) + 1 :=
    Nat.dvd_iff_mod_eq_zero.mpr h
  have hZ := (ZMod.natCast_eq_zero_iff _ p).mpr (hd.trans hN)
  rw [Nat.cast_add,Nat.cast_sum,Nat.cast_one] at hZ
  simp only [Nat.cast_pow] at hZ
  have hRange : (∑ k ∈ Finset.Icc 1 (n-1), (k : ZMod p)^(n-1)) =
      ∑ k ∈ Finset.range n, (k : ZMod p)^(n-1) := by
    apply Finset.sum_subset
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k hk hk'
      have hkn := Finset.mem_range.mp hk
      have hk0 : k = 0 := by
        by_contra hne
        exact hk' (Finset.mem_Icc.mpr (by omega))
      simp [hk0,he]
  have hBlock := block_sum p (n/p) (n-1)
  rw [Nat.div_mul_cancel hd,residues_sum,field_sum p (n-1) he] at hBlock
  rw [hRange,hBlock] at hZ
  have hDiv : (p-1) ∣ (n-1) := by
    by_contra hNot
    simp [hNot] at hZ
  refine ⟨hDiv,?_⟩
  rw [ite_eq_left hDiv,mul_neg_one,neg_add_eq_sub] at hZ
  have hOne := congrArg ZMod.val (eq_of_sub_eq_zero hZ)
  rw [ZMod.val_one_eq_one_mod,ZMod.val_natCast,Nat.mod_eq_of_lt hp.one_lt] at hOne
  exact hOne.symm

private theorem excludes_giuga {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hd : p ∣ n) (hBad : ¬ ((p-1) ∣ (n-1) ∧ (n/p)%p = 1)) (h : IsGiugaMatch n) :
    n.Prime := (hBad (giuga_necessary hn hp hd h)).elim


private theorem shard_2_17 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 17) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 2)
  · exact fun _ => (by norm_num : Nat.Prime 3)
  · exact excludes_giuga (n := 4) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 5)
  · exact excludes_giuga (n := 6) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 7)
  · exact excludes_giuga (n := 8) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 9) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 10) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 11)
  · exact excludes_giuga (n := 12) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 13)
  · exact excludes_giuga (n := 14) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 15) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 16) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 17)

private theorem shard_18_33 (n : ℕ) (hlo : 18 ≤ n) (hhi : n ≤ 33) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 18) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 19)
  · exact excludes_giuga (n := 20) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 21) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 22) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 23)
  · exact excludes_giuga (n := 24) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 25) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 26) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 27) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 28) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 29)
  · exact excludes_giuga (n := 30) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 31)
  · exact excludes_giuga (n := 32) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 33) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_2_33 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 33) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 17
  · exact shard_2_17 n hlo h
  · exact shard_18_33 n (by omega) hhi

private theorem shard_34_49 (n : ℕ) (hlo : 34 ≤ n) (hhi : n ≤ 49) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 34) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 35) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 36) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 37)
  · exact excludes_giuga (n := 38) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 39) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 40) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 41)
  · exact excludes_giuga (n := 42) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 43)
  · exact excludes_giuga (n := 44) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 45) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 46) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 47)
  · exact excludes_giuga (n := 48) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 49) (p := 7) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_50_64 (n : ℕ) (hlo : 50 ≤ n) (hhi : n ≤ 64) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 50) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 51) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 52) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 53)
  · exact excludes_giuga (n := 54) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 55) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 56) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 57) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 58) (p := 29) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 59)
  · exact excludes_giuga (n := 60) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 61)
  · exact excludes_giuga (n := 62) (p := 31) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 63) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 64) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_34_64 (n : ℕ) (hlo : 34 ≤ n) (hhi : n ≤ 64) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 49
  · exact shard_34_49 n hlo h
  · exact shard_50_64 n (by omega) hhi

private theorem shard_2_64 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 64) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 33
  · exact shard_2_33 n hlo h
  · exact shard_34_64 n (by omega) hhi

private theorem shard_65_80 (n : ℕ) (hlo : 65 ≤ n) (hhi : n ≤ 80) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 65) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 66) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 67)
  · exact excludes_giuga (n := 68) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 69) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 70) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 71)
  · exact excludes_giuga (n := 72) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 73)
  · exact excludes_giuga (n := 74) (p := 37) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 75) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 76) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 77) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 78) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 79)
  · exact excludes_giuga (n := 80) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_81_95 (n : ℕ) (hlo : 81 ≤ n) (hhi : n ≤ 95) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 81) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 82) (p := 41) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 83)
  · exact excludes_giuga (n := 84) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 85) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 86) (p := 43) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 87) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 88) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 89)
  · exact excludes_giuga (n := 90) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 91) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 92) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 93) (p := 31) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 94) (p := 47) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 95) (p := 5) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_65_95 (n : ℕ) (hlo : 65 ≤ n) (hhi : n ≤ 95) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 80
  · exact shard_65_80 n hlo h
  · exact shard_81_95 n (by omega) hhi

private theorem shard_96_111 (n : ℕ) (hlo : 96 ≤ n) (hhi : n ≤ 111) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 96) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 97)
  · exact excludes_giuga (n := 98) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 99) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 100) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 101)
  · exact excludes_giuga (n := 102) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 103)
  · exact excludes_giuga (n := 104) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 105) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 106) (p := 53) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 107)
  · exact excludes_giuga (n := 108) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 109)
  · exact excludes_giuga (n := 110) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 111) (p := 37) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_112_126 (n : ℕ) (hlo : 112 ≤ n) (hhi : n ≤ 126) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 112) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 113)
  · exact excludes_giuga (n := 114) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 115) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 116) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 117) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 118) (p := 59) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 119) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 120) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 121) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 122) (p := 61) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 123) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 124) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 125) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 126) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_96_126 (n : ℕ) (hlo : 96 ≤ n) (hhi : n ≤ 126) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 111
  · exact shard_96_111 n hlo h
  · exact shard_112_126 n (by omega) hhi

private theorem shard_65_126 (n : ℕ) (hlo : 65 ≤ n) (hhi : n ≤ 126) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 95
  · exact shard_65_95 n hlo h
  · exact shard_96_126 n (by omega) hhi

private theorem shard_2_126 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 126) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 64
  · exact shard_2_64 n hlo h
  · exact shard_65_126 n (by omega) hhi

private theorem shard_127_142 (n : ℕ) (hlo : 127 ≤ n) (hhi : n ≤ 142) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 127)
  · exact excludes_giuga (n := 128) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 129) (p := 43) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 130) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 131)
  · exact excludes_giuga (n := 132) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 133) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 134) (p := 67) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 135) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 136) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 137)
  · exact excludes_giuga (n := 138) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 139)
  · exact excludes_giuga (n := 140) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 141) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 142) (p := 71) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_143_158 (n : ℕ) (hlo : 143 ≤ n) (hhi : n ≤ 158) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 143) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 144) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 145) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 146) (p := 73) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 147) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 148) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 149)
  · exact excludes_giuga (n := 150) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 151)
  · exact excludes_giuga (n := 152) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 153) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 154) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 155) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 156) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 157)
  · exact excludes_giuga (n := 158) (p := 79) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_127_158 (n : ℕ) (hlo : 127 ≤ n) (hhi : n ≤ 158) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 142
  · exact shard_127_142 n hlo h
  · exact shard_143_158 n (by omega) hhi

private theorem shard_159_174 (n : ℕ) (hlo : 159 ≤ n) (hhi : n ≤ 174) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 159) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 160) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 161) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 162) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 163)
  · exact excludes_giuga (n := 164) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 165) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 166) (p := 83) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 167)
  · exact excludes_giuga (n := 168) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 169) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 170) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 171) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 172) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 173)
  · exact excludes_giuga (n := 174) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_175_189 (n : ℕ) (hlo : 175 ≤ n) (hhi : n ≤ 189) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 175) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 176) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 177) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 178) (p := 89) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 179)
  · exact excludes_giuga (n := 180) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 181)
  · exact excludes_giuga (n := 182) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 183) (p := 61) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 184) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 185) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 186) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 187) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 188) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 189) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_159_189 (n : ℕ) (hlo : 159 ≤ n) (hhi : n ≤ 189) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 174
  · exact shard_159_174 n hlo h
  · exact shard_175_189 n (by omega) hhi

private theorem shard_127_189 (n : ℕ) (hlo : 127 ≤ n) (hhi : n ≤ 189) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 158
  · exact shard_127_158 n hlo h
  · exact shard_159_189 n (by omega) hhi

private theorem shard_190_205 (n : ℕ) (hlo : 190 ≤ n) (hhi : n ≤ 205) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 190) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 191)
  · exact excludes_giuga (n := 192) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 193)
  · exact excludes_giuga (n := 194) (p := 97) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 195) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 196) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 197)
  · exact excludes_giuga (n := 198) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 199)
  · exact excludes_giuga (n := 200) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 201) (p := 67) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 202) (p := 101) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 203) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 204) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 205) (p := 41) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_206_220 (n : ℕ) (hlo : 206 ≤ n) (hhi : n ≤ 220) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 206) (p := 103) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 207) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 208) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 209) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 210) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 211)
  · exact excludes_giuga (n := 212) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 213) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 214) (p := 107) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 215) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 216) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 217) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 218) (p := 109) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 219) (p := 73) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 220) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_190_220 (n : ℕ) (hlo : 190 ≤ n) (hhi : n ≤ 220) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 205
  · exact shard_190_205 n hlo h
  · exact shard_206_220 n (by omega) hhi

private theorem shard_221_236 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 236) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 221) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 222) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 223)
  · exact excludes_giuga (n := 224) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 225) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 226) (p := 113) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 227)
  · exact excludes_giuga (n := 228) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 229)
  · exact excludes_giuga (n := 230) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 231) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 232) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 233)
  · exact excludes_giuga (n := 234) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 235) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 236) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_237_251 (n : ℕ) (hlo : 237 ≤ n) (hhi : n ≤ 251) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 237) (p := 79) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 238) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 239)
  · exact excludes_giuga (n := 240) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 241)
  · exact excludes_giuga (n := 242) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 243) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 244) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 245) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 246) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 247) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 248) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 249) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 250) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 251)

private theorem shard_221_251 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 251) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 236
  · exact shard_221_236 n hlo h
  · exact shard_237_251 n (by omega) hhi

private theorem shard_190_251 (n : ℕ) (hlo : 190 ≤ n) (hhi : n ≤ 251) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 220
  · exact shard_190_220 n hlo h
  · exact shard_221_251 n (by omega) hhi

private theorem shard_127_251 (n : ℕ) (hlo : 127 ≤ n) (hhi : n ≤ 251) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 189
  · exact shard_127_189 n hlo h
  · exact shard_190_251 n (by omega) hhi

private theorem shard_2_251 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 251) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 126
  · exact shard_2_126 n hlo h
  · exact shard_127_251 n (by omega) hhi

private theorem shard_252_267 (n : ℕ) (hlo : 252 ≤ n) (hhi : n ≤ 267) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 252) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 253) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 254) (p := 127) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 255) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 256) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 257)
  · exact excludes_giuga (n := 258) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 259) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 260) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 261) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 262) (p := 131) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 263)
  · exact excludes_giuga (n := 264) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 265) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 266) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 267) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_268_283 (n : ℕ) (hlo : 268 ≤ n) (hhi : n ≤ 283) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 268) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 269)
  · exact excludes_giuga (n := 270) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 271)
  · exact excludes_giuga (n := 272) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 273) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 274) (p := 137) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 275) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 276) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 277)
  · exact excludes_giuga (n := 278) (p := 139) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 279) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 280) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 281)
  · exact excludes_giuga (n := 282) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 283)

private theorem shard_252_283 (n : ℕ) (hlo : 252 ≤ n) (hhi : n ≤ 283) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 267
  · exact shard_252_267 n hlo h
  · exact shard_268_283 n (by omega) hhi

private theorem shard_284_299 (n : ℕ) (hlo : 284 ≤ n) (hhi : n ≤ 299) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 284) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 285) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 286) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 287) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 288) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 289) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 290) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 291) (p := 97) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 292) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 293)
  · exact excludes_giuga (n := 294) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 295) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 296) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 297) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 298) (p := 149) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 299) (p := 13) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_300_314 (n : ℕ) (hlo : 300 ≤ n) (hhi : n ≤ 314) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 300) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 301) (p := 43) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 302) (p := 151) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 303) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 304) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 305) (p := 61) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 306) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 307)
  · exact excludes_giuga (n := 308) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 309) (p := 103) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 310) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 311)
  · exact excludes_giuga (n := 312) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 313)
  · exact excludes_giuga (n := 314) (p := 157) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_284_314 (n : ℕ) (hlo : 284 ≤ n) (hhi : n ≤ 314) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 299
  · exact shard_284_299 n hlo h
  · exact shard_300_314 n (by omega) hhi

private theorem shard_252_314 (n : ℕ) (hlo : 252 ≤ n) (hhi : n ≤ 314) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 283
  · exact shard_252_283 n hlo h
  · exact shard_284_314 n (by omega) hhi

private theorem shard_315_330 (n : ℕ) (hlo : 315 ≤ n) (hhi : n ≤ 330) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 315) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 316) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 317)
  · exact excludes_giuga (n := 318) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 319) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 320) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 321) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 322) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 323) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 324) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 325) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 326) (p := 163) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 327) (p := 109) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 328) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 329) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 330) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_331_345 (n : ℕ) (hlo : 331 ≤ n) (hhi : n ≤ 345) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 331)
  · exact excludes_giuga (n := 332) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 333) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 334) (p := 167) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 335) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 336) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 337)
  · exact excludes_giuga (n := 338) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 339) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 340) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 341) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 342) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 343) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 344) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 345) (p := 5) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_315_345 (n : ℕ) (hlo : 315 ≤ n) (hhi : n ≤ 345) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 330
  · exact shard_315_330 n hlo h
  · exact shard_331_345 n (by omega) hhi

private theorem shard_346_361 (n : ℕ) (hlo : 346 ≤ n) (hhi : n ≤ 361) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 346) (p := 173) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 347)
  · exact excludes_giuga (n := 348) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 349)
  · exact excludes_giuga (n := 350) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 351) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 352) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 353)
  · exact excludes_giuga (n := 354) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 355) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 356) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 357) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 358) (p := 179) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 359)
  · exact excludes_giuga (n := 360) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 361) (p := 19) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_362_376 (n : ℕ) (hlo : 362 ≤ n) (hhi : n ≤ 376) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 362) (p := 181) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 363) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 364) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 365) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 366) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 367)
  · exact excludes_giuga (n := 368) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 369) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 370) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 371) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 372) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 373)
  · exact excludes_giuga (n := 374) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 375) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 376) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_346_376 (n : ℕ) (hlo : 346 ≤ n) (hhi : n ≤ 376) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 361
  · exact shard_346_361 n hlo h
  · exact shard_362_376 n (by omega) hhi

private theorem shard_315_376 (n : ℕ) (hlo : 315 ≤ n) (hhi : n ≤ 376) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 345
  · exact shard_315_345 n hlo h
  · exact shard_346_376 n (by omega) hhi

private theorem shard_252_376 (n : ℕ) (hlo : 252 ≤ n) (hhi : n ≤ 376) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 314
  · exact shard_252_314 n hlo h
  · exact shard_315_376 n (by omega) hhi

private theorem shard_377_392 (n : ℕ) (hlo : 377 ≤ n) (hhi : n ≤ 392) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 377) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 378) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 379)
  · exact excludes_giuga (n := 380) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 381) (p := 127) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 382) (p := 191) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 383)
  · exact excludes_giuga (n := 384) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 385) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 386) (p := 193) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 387) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 388) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 389)
  · exact excludes_giuga (n := 390) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 391) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 392) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_393_408 (n : ℕ) (hlo : 393 ≤ n) (hhi : n ≤ 408) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 393) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 394) (p := 197) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 395) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 396) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 397)
  · exact excludes_giuga (n := 398) (p := 199) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 399) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 400) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 401)
  · exact excludes_giuga (n := 402) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 403) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 404) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 405) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 406) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 407) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 408) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_377_408 (n : ℕ) (hlo : 377 ≤ n) (hhi : n ≤ 408) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 392
  · exact shard_377_392 n hlo h
  · exact shard_393_408 n (by omega) hhi

private theorem shard_409_424 (n : ℕ) (hlo : 409 ≤ n) (hhi : n ≤ 424) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 409)
  · exact excludes_giuga (n := 410) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 411) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 412) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 413) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 414) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 415) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 416) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 417) (p := 139) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 418) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 419)
  · exact excludes_giuga (n := 420) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 421)
  · exact excludes_giuga (n := 422) (p := 211) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 423) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 424) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_425_439 (n : ℕ) (hlo : 425 ≤ n) (hhi : n ≤ 439) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 425) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 426) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 427) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 428) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 429) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 430) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 431)
  · exact excludes_giuga (n := 432) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 433)
  · exact excludes_giuga (n := 434) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 435) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 436) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 437) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 438) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 439)

private theorem shard_409_439 (n : ℕ) (hlo : 409 ≤ n) (hhi : n ≤ 439) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 424
  · exact shard_409_424 n hlo h
  · exact shard_425_439 n (by omega) hhi

private theorem shard_377_439 (n : ℕ) (hlo : 377 ≤ n) (hhi : n ≤ 439) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 408
  · exact shard_377_408 n hlo h
  · exact shard_409_439 n (by omega) hhi

private theorem shard_440_455 (n : ℕ) (hlo : 440 ≤ n) (hhi : n ≤ 455) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 440) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 441) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 442) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 443)
  · exact excludes_giuga (n := 444) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 445) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 446) (p := 223) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 447) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 448) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 449)
  · exact excludes_giuga (n := 450) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 451) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 452) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 453) (p := 151) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 454) (p := 227) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 455) (p := 5) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_456_470 (n : ℕ) (hlo : 456 ≤ n) (hhi : n ≤ 470) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 456) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 457)
  · exact excludes_giuga (n := 458) (p := 229) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 459) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 460) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 461)
  · exact excludes_giuga (n := 462) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 463)
  · exact excludes_giuga (n := 464) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 465) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 466) (p := 233) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 467)
  · exact excludes_giuga (n := 468) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 469) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 470) (p := 5) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_440_470 (n : ℕ) (hlo : 440 ≤ n) (hhi : n ≤ 470) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 455
  · exact shard_440_455 n hlo h
  · exact shard_456_470 n (by omega) hhi

private theorem shard_471_486 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 486) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 471) (p := 157) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 472) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 473) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 474) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 475) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 476) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 477) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 478) (p := 239) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 479)
  · exact excludes_giuga (n := 480) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 481) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 482) (p := 241) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 483) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 484) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 485) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 486) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_487_501 (n : ℕ) (hlo : 487 ≤ n) (hhi : n ≤ 501) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 487)
  · exact excludes_giuga (n := 488) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 489) (p := 163) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 490) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 491)
  · exact excludes_giuga (n := 492) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 493) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 494) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 495) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 496) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 497) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 498) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 499)
  · exact excludes_giuga (n := 500) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 501) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_471_501 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 501) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 486
  · exact shard_471_486 n hlo h
  · exact shard_487_501 n (by omega) hhi

private theorem shard_440_501 (n : ℕ) (hlo : 440 ≤ n) (hhi : n ≤ 501) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 470
  · exact shard_440_470 n hlo h
  · exact shard_471_501 n (by omega) hhi

private theorem shard_377_501 (n : ℕ) (hlo : 377 ≤ n) (hhi : n ≤ 501) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 439
  · exact shard_377_439 n hlo h
  · exact shard_440_501 n (by omega) hhi

private theorem shard_252_501 (n : ℕ) (hlo : 252 ≤ n) (hhi : n ≤ 501) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 376
  · exact shard_252_376 n hlo h
  · exact shard_377_501 n (by omega) hhi

private theorem shard_2_501 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 501) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 251
  · exact shard_2_251 n hlo h
  · exact shard_252_501 n (by omega) hhi

private theorem shard_502_517 (n : ℕ) (hlo : 502 ≤ n) (hhi : n ≤ 517) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 502) (p := 251) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 503)
  · exact excludes_giuga (n := 504) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 505) (p := 101) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 506) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 507) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 508) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 509)
  · exact excludes_giuga (n := 510) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 511) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 512) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 513) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 514) (p := 257) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 515) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 516) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 517) (p := 11) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_518_533 (n : ℕ) (hlo : 518 ≤ n) (hhi : n ≤ 533) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 518) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 519) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 520) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 521)
  · exact excludes_giuga (n := 522) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 523)
  · exact excludes_giuga (n := 524) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 525) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 526) (p := 263) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 527) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 528) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 529) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 530) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 531) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 532) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 533) (p := 13) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_502_533 (n : ℕ) (hlo : 502 ≤ n) (hhi : n ≤ 533) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 517
  · exact shard_502_517 n hlo h
  · exact shard_518_533 n (by omega) hhi

private theorem shard_534_549 (n : ℕ) (hlo : 534 ≤ n) (hhi : n ≤ 549) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 534) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 535) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 536) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 537) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 538) (p := 269) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 539) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 540) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 541)
  · exact excludes_giuga (n := 542) (p := 271) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 543) (p := 181) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 544) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 545) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 546) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 547)
  · exact excludes_giuga (n := 548) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 549) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_550_564 (n : ℕ) (hlo : 550 ≤ n) (hhi : n ≤ 564) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 550) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 551) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 552) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 553) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 554) (p := 277) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 555) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 556) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 557)
  · exact excludes_giuga (n := 558) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 559) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 560) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 561) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 562) (p := 281) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 563)
  · exact excludes_giuga (n := 564) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_534_564 (n : ℕ) (hlo : 534 ≤ n) (hhi : n ≤ 564) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 549
  · exact shard_534_549 n hlo h
  · exact shard_550_564 n (by omega) hhi

private theorem shard_502_564 (n : ℕ) (hlo : 502 ≤ n) (hhi : n ≤ 564) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 533
  · exact shard_502_533 n hlo h
  · exact shard_534_564 n (by omega) hhi

private theorem shard_565_580 (n : ℕ) (hlo : 565 ≤ n) (hhi : n ≤ 580) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 565) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 566) (p := 283) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 567) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 568) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 569)
  · exact excludes_giuga (n := 570) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 571)
  · exact excludes_giuga (n := 572) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 573) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 574) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 575) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 576) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 577)
  · exact excludes_giuga (n := 578) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 579) (p := 193) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 580) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_581_595 (n : ℕ) (hlo : 581 ≤ n) (hhi : n ≤ 595) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 581) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 582) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 583) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 584) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 585) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 586) (p := 293) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 587)
  · exact excludes_giuga (n := 588) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 589) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 590) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 591) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 592) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 593)
  · exact excludes_giuga (n := 594) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 595) (p := 5) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_565_595 (n : ℕ) (hlo : 565 ≤ n) (hhi : n ≤ 595) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 580
  · exact shard_565_580 n hlo h
  · exact shard_581_595 n (by omega) hhi

private theorem shard_596_611 (n : ℕ) (hlo : 596 ≤ n) (hhi : n ≤ 611) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 596) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 597) (p := 199) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 598) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 599)
  · exact excludes_giuga (n := 600) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 601)
  · exact excludes_giuga (n := 602) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 603) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 604) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 605) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 606) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 607)
  · exact excludes_giuga (n := 608) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 609) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 610) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 611) (p := 13) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_612_626 (n : ℕ) (hlo : 612 ≤ n) (hhi : n ≤ 626) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 612) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 613)
  · exact excludes_giuga (n := 614) (p := 307) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 615) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 616) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 617)
  · exact excludes_giuga (n := 618) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 619)
  · exact excludes_giuga (n := 620) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 621) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 622) (p := 311) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 623) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 624) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 625) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 626) (p := 313) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_596_626 (n : ℕ) (hlo : 596 ≤ n) (hhi : n ≤ 626) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 611
  · exact shard_596_611 n hlo h
  · exact shard_612_626 n (by omega) hhi

private theorem shard_565_626 (n : ℕ) (hlo : 565 ≤ n) (hhi : n ≤ 626) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 595
  · exact shard_565_595 n hlo h
  · exact shard_596_626 n (by omega) hhi

private theorem shard_502_626 (n : ℕ) (hlo : 502 ≤ n) (hhi : n ≤ 626) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 564
  · exact shard_502_564 n hlo h
  · exact shard_565_626 n (by omega) hhi

private theorem shard_627_642 (n : ℕ) (hlo : 627 ≤ n) (hhi : n ≤ 642) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 627) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 628) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 629) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 630) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 631)
  · exact excludes_giuga (n := 632) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 633) (p := 211) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 634) (p := 317) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 635) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 636) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 637) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 638) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 639) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 640) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 641)
  · exact excludes_giuga (n := 642) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_643_658 (n : ℕ) (hlo : 643 ≤ n) (hhi : n ≤ 658) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 643)
  · exact excludes_giuga (n := 644) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 645) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 646) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 647)
  · exact excludes_giuga (n := 648) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 649) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 650) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 651) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 652) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 653)
  · exact excludes_giuga (n := 654) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 655) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 656) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 657) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 658) (p := 7) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_627_658 (n : ℕ) (hlo : 627 ≤ n) (hhi : n ≤ 658) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 642
  · exact shard_627_642 n hlo h
  · exact shard_643_658 n (by omega) hhi

private theorem shard_659_674 (n : ℕ) (hlo : 659 ≤ n) (hhi : n ≤ 674) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 659)
  · exact excludes_giuga (n := 660) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 661)
  · exact excludes_giuga (n := 662) (p := 331) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 663) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 664) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 665) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 666) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 667) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 668) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 669) (p := 223) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 670) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 671) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 672) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 673)
  · exact excludes_giuga (n := 674) (p := 337) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_675_689 (n : ℕ) (hlo : 675 ≤ n) (hhi : n ≤ 689) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 675) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 676) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 677)
  · exact excludes_giuga (n := 678) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 679) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 680) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 681) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 682) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 683)
  · exact excludes_giuga (n := 684) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 685) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 686) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 687) (p := 229) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 688) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 689) (p := 13) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_659_689 (n : ℕ) (hlo : 659 ≤ n) (hhi : n ≤ 689) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 674
  · exact shard_659_674 n hlo h
  · exact shard_675_689 n (by omega) hhi

private theorem shard_627_689 (n : ℕ) (hlo : 627 ≤ n) (hhi : n ≤ 689) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 658
  · exact shard_627_658 n hlo h
  · exact shard_659_689 n (by omega) hhi

private theorem shard_690_705 (n : ℕ) (hlo : 690 ≤ n) (hhi : n ≤ 705) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 690) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 691)
  · exact excludes_giuga (n := 692) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 693) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 694) (p := 347) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 695) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 696) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 697) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 698) (p := 349) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 699) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 700) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 701)
  · exact excludes_giuga (n := 702) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 703) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 704) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 705) (p := 47) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_706_720 (n : ℕ) (hlo : 706 ≤ n) (hhi : n ≤ 720) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 706) (p := 353) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 707) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 708) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 709)
  · exact excludes_giuga (n := 710) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 711) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 712) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 713) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 714) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 715) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 716) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 717) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 718) (p := 359) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 719)
  · exact excludes_giuga (n := 720) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_690_720 (n : ℕ) (hlo : 690 ≤ n) (hhi : n ≤ 720) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 705
  · exact shard_690_705 n hlo h
  · exact shard_706_720 n (by omega) hhi

private theorem shard_721_736 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 736) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 721) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 722) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 723) (p := 241) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 724) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 725) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 726) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 727)
  · exact excludes_giuga (n := 728) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 729) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 730) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 731) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 732) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 733)
  · exact excludes_giuga (n := 734) (p := 367) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 735) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 736) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_737_751 (n : ℕ) (hlo : 737 ≤ n) (hhi : n ≤ 751) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 737) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 738) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 739)
  · exact excludes_giuga (n := 740) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 741) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 742) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 743)
  · exact excludes_giuga (n := 744) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 745) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 746) (p := 373) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 747) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 748) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 749) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 750) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 751)

private theorem shard_721_751 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 751) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 736
  · exact shard_721_736 n hlo h
  · exact shard_737_751 n (by omega) hhi

private theorem shard_690_751 (n : ℕ) (hlo : 690 ≤ n) (hhi : n ≤ 751) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 720
  · exact shard_690_720 n hlo h
  · exact shard_721_751 n (by omega) hhi

private theorem shard_627_751 (n : ℕ) (hlo : 627 ≤ n) (hhi : n ≤ 751) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 689
  · exact shard_627_689 n hlo h
  · exact shard_690_751 n (by omega) hhi

private theorem shard_502_751 (n : ℕ) (hlo : 502 ≤ n) (hhi : n ≤ 751) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 626
  · exact shard_502_626 n hlo h
  · exact shard_627_751 n (by omega) hhi

private theorem shard_752_767 (n : ℕ) (hlo : 752 ≤ n) (hhi : n ≤ 767) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 752) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 753) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 754) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 755) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 756) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 757)
  · exact excludes_giuga (n := 758) (p := 379) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 759) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 760) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 761)
  · exact excludes_giuga (n := 762) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 763) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 764) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 765) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 766) (p := 383) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 767) (p := 13) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_768_783 (n : ℕ) (hlo : 768 ≤ n) (hhi : n ≤ 783) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 768) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 769)
  · exact excludes_giuga (n := 770) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 771) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 772) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 773)
  · exact excludes_giuga (n := 774) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 775) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 776) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 777) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 778) (p := 389) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 779) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 780) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 781) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 782) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 783) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_752_783 (n : ℕ) (hlo : 752 ≤ n) (hhi : n ≤ 783) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 767
  · exact shard_752_767 n hlo h
  · exact shard_768_783 n (by omega) hhi

private theorem shard_784_799 (n : ℕ) (hlo : 784 ≤ n) (hhi : n ≤ 799) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 784) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 785) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 786) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 787)
  · exact excludes_giuga (n := 788) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 789) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 790) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 791) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 792) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 793) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 794) (p := 397) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 795) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 796) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 797)
  · exact excludes_giuga (n := 798) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 799) (p := 17) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_800_814 (n : ℕ) (hlo : 800 ≤ n) (hhi : n ≤ 814) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 800) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 801) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 802) (p := 401) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 803) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 804) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 805) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 806) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 807) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 808) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 809)
  · exact excludes_giuga (n := 810) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 811)
  · exact excludes_giuga (n := 812) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 813) (p := 271) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 814) (p := 11) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_784_814 (n : ℕ) (hlo : 784 ≤ n) (hhi : n ≤ 814) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 799
  · exact shard_784_799 n hlo h
  · exact shard_800_814 n (by omega) hhi

private theorem shard_752_814 (n : ℕ) (hlo : 752 ≤ n) (hhi : n ≤ 814) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 783
  · exact shard_752_783 n hlo h
  · exact shard_784_814 n (by omega) hhi

private theorem shard_815_830 (n : ℕ) (hlo : 815 ≤ n) (hhi : n ≤ 830) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 815) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 816) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 817) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 818) (p := 409) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 819) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 820) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 821)
  · exact excludes_giuga (n := 822) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 823)
  · exact excludes_giuga (n := 824) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 825) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 826) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 827)
  · exact excludes_giuga (n := 828) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 829)
  · exact excludes_giuga (n := 830) (p := 5) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_831_845 (n : ℕ) (hlo : 831 ≤ n) (hhi : n ≤ 845) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 831) (p := 277) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 832) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 833) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 834) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 835) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 836) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 837) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 838) (p := 419) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 839)
  · exact excludes_giuga (n := 840) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 841) (p := 29) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 842) (p := 421) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 843) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 844) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 845) (p := 5) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_815_845 (n : ℕ) (hlo : 815 ≤ n) (hhi : n ≤ 845) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 830
  · exact shard_815_830 n hlo h
  · exact shard_831_845 n (by omega) hhi

private theorem shard_846_861 (n : ℕ) (hlo : 846 ≤ n) (hhi : n ≤ 861) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 846) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 847) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 848) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 849) (p := 283) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 850) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 851) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 852) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 853)
  · exact excludes_giuga (n := 854) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 855) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 856) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 857)
  · exact excludes_giuga (n := 858) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 859)
  · exact excludes_giuga (n := 860) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 861) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_862_876 (n : ℕ) (hlo : 862 ≤ n) (hhi : n ≤ 876) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 862) (p := 431) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 863)
  · exact excludes_giuga (n := 864) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 865) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 866) (p := 433) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 867) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 868) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 869) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 870) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 871) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 872) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 873) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 874) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 875) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 876) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_846_876 (n : ℕ) (hlo : 846 ≤ n) (hhi : n ≤ 876) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 861
  · exact shard_846_861 n hlo h
  · exact shard_862_876 n (by omega) hhi

private theorem shard_815_876 (n : ℕ) (hlo : 815 ≤ n) (hhi : n ≤ 876) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 845
  · exact shard_815_845 n hlo h
  · exact shard_846_876 n (by omega) hhi

private theorem shard_752_876 (n : ℕ) (hlo : 752 ≤ n) (hhi : n ≤ 876) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 814
  · exact shard_752_814 n hlo h
  · exact shard_815_876 n (by omega) hhi

private theorem shard_877_892 (n : ℕ) (hlo : 877 ≤ n) (hhi : n ≤ 892) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 877)
  · exact excludes_giuga (n := 878) (p := 439) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 879) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 880) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 881)
  · exact excludes_giuga (n := 882) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 883)
  · exact excludes_giuga (n := 884) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 885) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 886) (p := 443) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 887)
  · exact excludes_giuga (n := 888) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 889) (p := 127) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 890) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 891) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 892) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_893_908 (n : ℕ) (hlo : 893 ≤ n) (hhi : n ≤ 908) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 893) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 894) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 895) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 896) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 897) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 898) (p := 449) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 899) (p := 29) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 900) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 901) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 902) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 903) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 904) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 905) (p := 181) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 906) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 907)
  · exact excludes_giuga (n := 908) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_877_908 (n : ℕ) (hlo : 877 ≤ n) (hhi : n ≤ 908) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 892
  · exact shard_877_892 n hlo h
  · exact shard_893_908 n (by omega) hhi

private theorem shard_909_924 (n : ℕ) (hlo : 909 ≤ n) (hhi : n ≤ 924) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 909) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 910) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 911)
  · exact excludes_giuga (n := 912) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 913) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 914) (p := 457) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 915) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 916) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 917) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 918) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 919)
  · exact excludes_giuga (n := 920) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 921) (p := 307) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 922) (p := 461) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 923) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 924) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_925_939 (n : ℕ) (hlo : 925 ≤ n) (hhi : n ≤ 939) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 925) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 926) (p := 463) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 927) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 928) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 929)
  · exact excludes_giuga (n := 930) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 931) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 932) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 933) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 934) (p := 467) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 935) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 936) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 937)
  · exact excludes_giuga (n := 938) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 939) (p := 313) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_909_939 (n : ℕ) (hlo : 909 ≤ n) (hhi : n ≤ 939) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 924
  · exact shard_909_924 n hlo h
  · exact shard_925_939 n (by omega) hhi

private theorem shard_877_939 (n : ℕ) (hlo : 877 ≤ n) (hhi : n ≤ 939) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 908
  · exact shard_877_908 n hlo h
  · exact shard_909_939 n (by omega) hhi

private theorem shard_940_955 (n : ℕ) (hlo : 940 ≤ n) (hhi : n ≤ 955) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 940) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 941)
  · exact excludes_giuga (n := 942) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 943) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 944) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 945) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 946) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 947)
  · exact excludes_giuga (n := 948) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 949) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 950) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 951) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 952) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 953)
  · exact excludes_giuga (n := 954) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 955) (p := 5) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_956_970 (n : ℕ) (hlo : 956 ≤ n) (hhi : n ≤ 970) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 956) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 957) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 958) (p := 479) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 959) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 960) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 961) (p := 31) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 962) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 963) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 964) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 965) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 966) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 967)
  · exact excludes_giuga (n := 968) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 969) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 970) (p := 5) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_940_970 (n : ℕ) (hlo : 940 ≤ n) (hhi : n ≤ 970) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 955
  · exact shard_940_955 n hlo h
  · exact shard_956_970 n (by omega) hhi

private theorem shard_971_986 (n : ℕ) (hlo : 971 ≤ n) (hhi : n ≤ 986) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 971)
  · exact excludes_giuga (n := 972) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 973) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 974) (p := 487) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 975) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 976) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 977)
  · exact excludes_giuga (n := 978) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 979) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 980) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 981) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 982) (p := 491) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 983)
  · exact excludes_giuga (n := 984) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 985) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 986) (p := 17) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_987_1001 (n : ℕ) (hlo : 987 ≤ n) (hhi : n ≤ 1001) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 987) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 988) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 989) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 990) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 991)
  · exact excludes_giuga (n := 992) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 993) (p := 331) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 994) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 995) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 996) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 997)
  · exact excludes_giuga (n := 998) (p := 499) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 999) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1000) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1001) (p := 7) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_971_1001 (n : ℕ) (hlo : 971 ≤ n) (hhi : n ≤ 1001) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 986
  · exact shard_971_986 n hlo h
  · exact shard_987_1001 n (by omega) hhi

private theorem shard_940_1001 (n : ℕ) (hlo : 940 ≤ n) (hhi : n ≤ 1001) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 970
  · exact shard_940_970 n hlo h
  · exact shard_971_1001 n (by omega) hhi

private theorem shard_877_1001 (n : ℕ) (hlo : 877 ≤ n) (hhi : n ≤ 1001) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 939
  · exact shard_877_939 n hlo h
  · exact shard_940_1001 n (by omega) hhi

private theorem shard_752_1001 (n : ℕ) (hlo : 752 ≤ n) (hhi : n ≤ 1001) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 876
  · exact shard_752_876 n hlo h
  · exact shard_877_1001 n (by omega) hhi

private theorem shard_502_1001 (n : ℕ) (hlo : 502 ≤ n) (hhi : n ≤ 1001) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 751
  · exact shard_502_751 n hlo h
  · exact shard_752_1001 n (by omega) hhi

private theorem shard_2_1001 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 1001) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 501
  · exact shard_2_501 n hlo h
  · exact shard_502_1001 n (by omega) hhi

private theorem shard_1002_1017 (n : ℕ) (hlo : 1002 ≤ n) (hhi : n ≤ 1017) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1002) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1003) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1004) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1005) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1006) (p := 503) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1007) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1008) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1009)
  · exact excludes_giuga (n := 1010) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1011) (p := 337) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1012) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1013)
  · exact excludes_giuga (n := 1014) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1015) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1016) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1017) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1018_1033 (n : ℕ) (hlo : 1018 ≤ n) (hhi : n ≤ 1033) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1018) (p := 509) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1019)
  · exact excludes_giuga (n := 1020) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1021)
  · exact excludes_giuga (n := 1022) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1023) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1024) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1025) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1026) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1027) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1028) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1029) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1030) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1031)
  · exact excludes_giuga (n := 1032) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1033)

private theorem shard_1002_1033 (n : ℕ) (hlo : 1002 ≤ n) (hhi : n ≤ 1033) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1017
  · exact shard_1002_1017 n hlo h
  · exact shard_1018_1033 n (by omega) hhi

private theorem shard_1034_1049 (n : ℕ) (hlo : 1034 ≤ n) (hhi : n ≤ 1049) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1034) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1035) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1036) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1037) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1038) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1039)
  · exact excludes_giuga (n := 1040) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1041) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1042) (p := 521) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1043) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1044) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1045) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1046) (p := 523) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1047) (p := 349) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1048) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1049)

private theorem shard_1050_1064 (n : ℕ) (hlo : 1050 ≤ n) (hhi : n ≤ 1064) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1050) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1051)
  · exact excludes_giuga (n := 1052) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1053) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1054) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1055) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1056) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1057) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1058) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1059) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1060) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1061)
  · exact excludes_giuga (n := 1062) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1063)
  · exact excludes_giuga (n := 1064) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1034_1064 (n : ℕ) (hlo : 1034 ≤ n) (hhi : n ≤ 1064) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1049
  · exact shard_1034_1049 n hlo h
  · exact shard_1050_1064 n (by omega) hhi

private theorem shard_1002_1064 (n : ℕ) (hlo : 1002 ≤ n) (hhi : n ≤ 1064) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1033
  · exact shard_1002_1033 n hlo h
  · exact shard_1034_1064 n (by omega) hhi

private theorem shard_1065_1080 (n : ℕ) (hlo : 1065 ≤ n) (hhi : n ≤ 1080) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1065) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1066) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1067) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1068) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1069)
  · exact excludes_giuga (n := 1070) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1071) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1072) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1073) (p := 29) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1074) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1075) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1076) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1077) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1078) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1079) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1080) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1081_1095 (n : ℕ) (hlo : 1081 ≤ n) (hhi : n ≤ 1095) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1081) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1082) (p := 541) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1083) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1084) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1085) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1086) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1087)
  · exact excludes_giuga (n := 1088) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1089) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1090) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1091)
  · exact excludes_giuga (n := 1092) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1093)
  · exact excludes_giuga (n := 1094) (p := 547) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1095) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1065_1095 (n : ℕ) (hlo : 1065 ≤ n) (hhi : n ≤ 1095) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1080
  · exact shard_1065_1080 n hlo h
  · exact shard_1081_1095 n (by omega) hhi

private theorem shard_1096_1111 (n : ℕ) (hlo : 1096 ≤ n) (hhi : n ≤ 1111) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1096) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1097)
  · exact excludes_giuga (n := 1098) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1099) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1100) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1101) (p := 367) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1102) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1103)
  · exact excludes_giuga (n := 1104) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1105) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1106) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1107) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1108) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1109)
  · exact excludes_giuga (n := 1110) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1111) (p := 11) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1112_1126 (n : ℕ) (hlo : 1112 ≤ n) (hhi : n ≤ 1126) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1112) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1113) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1114) (p := 557) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1115) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1116) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1117)
  · exact excludes_giuga (n := 1118) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1119) (p := 373) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1120) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1121) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1122) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1123)
  · exact excludes_giuga (n := 1124) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1125) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1126) (p := 563) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1096_1126 (n : ℕ) (hlo : 1096 ≤ n) (hhi : n ≤ 1126) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1111
  · exact shard_1096_1111 n hlo h
  · exact shard_1112_1126 n (by omega) hhi

private theorem shard_1065_1126 (n : ℕ) (hlo : 1065 ≤ n) (hhi : n ≤ 1126) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1095
  · exact shard_1065_1095 n hlo h
  · exact shard_1096_1126 n (by omega) hhi

private theorem shard_1002_1126 (n : ℕ) (hlo : 1002 ≤ n) (hhi : n ≤ 1126) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1064
  · exact shard_1002_1064 n hlo h
  · exact shard_1065_1126 n (by omega) hhi

private theorem shard_1127_1142 (n : ℕ) (hlo : 1127 ≤ n) (hhi : n ≤ 1142) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1127) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1128) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1129)
  · exact excludes_giuga (n := 1130) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1131) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1132) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1133) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1134) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1135) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1136) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1137) (p := 379) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1138) (p := 569) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1139) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1140) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1141) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1142) (p := 571) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1143_1158 (n : ℕ) (hlo : 1143 ≤ n) (hhi : n ≤ 1158) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1143) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1144) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1145) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1146) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1147) (p := 31) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1148) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1149) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1150) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1151)
  · exact excludes_giuga (n := 1152) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1153)
  · exact excludes_giuga (n := 1154) (p := 577) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1155) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1156) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1157) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1158) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1127_1158 (n : ℕ) (hlo : 1127 ≤ n) (hhi : n ≤ 1158) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1142
  · exact shard_1127_1142 n hlo h
  · exact shard_1143_1158 n (by omega) hhi

private theorem shard_1159_1174 (n : ℕ) (hlo : 1159 ≤ n) (hhi : n ≤ 1174) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1159) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1160) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1161) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1162) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1163)
  · exact excludes_giuga (n := 1164) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1165) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1166) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1167) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1168) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1169) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1170) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1171)
  · exact excludes_giuga (n := 1172) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1173) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1174) (p := 587) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1175_1189 (n : ℕ) (hlo : 1175 ≤ n) (hhi : n ≤ 1189) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1175) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1176) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1177) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1178) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1179) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1180) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1181)
  · exact excludes_giuga (n := 1182) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1183) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1184) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1185) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1186) (p := 593) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1187)
  · exact excludes_giuga (n := 1188) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1189) (p := 29) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1159_1189 (n : ℕ) (hlo : 1159 ≤ n) (hhi : n ≤ 1189) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1174
  · exact shard_1159_1174 n hlo h
  · exact shard_1175_1189 n (by omega) hhi

private theorem shard_1127_1189 (n : ℕ) (hlo : 1127 ≤ n) (hhi : n ≤ 1189) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1158
  · exact shard_1127_1158 n hlo h
  · exact shard_1159_1189 n (by omega) hhi

private theorem shard_1190_1205 (n : ℕ) (hlo : 1190 ≤ n) (hhi : n ≤ 1205) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1190) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1191) (p := 397) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1192) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1193)
  · exact excludes_giuga (n := 1194) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1195) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1196) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1197) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1198) (p := 599) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1199) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1200) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1201)
  · exact excludes_giuga (n := 1202) (p := 601) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1203) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1204) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1205) (p := 241) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1206_1220 (n : ℕ) (hlo : 1206 ≤ n) (hhi : n ≤ 1220) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1206) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1207) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1208) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1209) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1210) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1211) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1212) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1213)
  · exact excludes_giuga (n := 1214) (p := 607) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1215) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1216) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1217)
  · exact excludes_giuga (n := 1218) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1219) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1220) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1190_1220 (n : ℕ) (hlo : 1190 ≤ n) (hhi : n ≤ 1220) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1205
  · exact shard_1190_1205 n hlo h
  · exact shard_1206_1220 n (by omega) hhi

private theorem shard_1221_1236 (n : ℕ) (hlo : 1221 ≤ n) (hhi : n ≤ 1236) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1221) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1222) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1223)
  · exact excludes_giuga (n := 1224) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1225) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1226) (p := 613) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1227) (p := 409) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1228) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1229)
  · exact excludes_giuga (n := 1230) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1231)
  · exact excludes_giuga (n := 1232) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1233) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1234) (p := 617) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1235) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1236) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1237_1251 (n : ℕ) (hlo : 1237 ≤ n) (hhi : n ≤ 1251) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 1237)
  · exact excludes_giuga (n := 1238) (p := 619) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1239) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1240) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1241) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1242) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1243) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1244) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1245) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1246) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1247) (p := 29) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1248) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1249)
  · exact excludes_giuga (n := 1250) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1251) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1221_1251 (n : ℕ) (hlo : 1221 ≤ n) (hhi : n ≤ 1251) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1236
  · exact shard_1221_1236 n hlo h
  · exact shard_1237_1251 n (by omega) hhi

private theorem shard_1190_1251 (n : ℕ) (hlo : 1190 ≤ n) (hhi : n ≤ 1251) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1220
  · exact shard_1190_1220 n hlo h
  · exact shard_1221_1251 n (by omega) hhi

private theorem shard_1127_1251 (n : ℕ) (hlo : 1127 ≤ n) (hhi : n ≤ 1251) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1189
  · exact shard_1127_1189 n hlo h
  · exact shard_1190_1251 n (by omega) hhi

private theorem shard_1002_1251 (n : ℕ) (hlo : 1002 ≤ n) (hhi : n ≤ 1251) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1126
  · exact shard_1002_1126 n hlo h
  · exact shard_1127_1251 n (by omega) hhi

private theorem shard_1252_1267 (n : ℕ) (hlo : 1252 ≤ n) (hhi : n ≤ 1267) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1252) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1253) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1254) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1255) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1256) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1257) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1258) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1259)
  · exact excludes_giuga (n := 1260) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1261) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1262) (p := 631) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1263) (p := 421) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1264) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1265) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1266) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1267) (p := 7) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1268_1283 (n : ℕ) (hlo : 1268 ≤ n) (hhi : n ≤ 1283) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1268) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1269) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1270) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1271) (p := 31) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1272) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1273) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1274) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1275) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1276) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1277)
  · exact excludes_giuga (n := 1278) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1279)
  · exact excludes_giuga (n := 1280) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1281) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1282) (p := 641) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1283)

private theorem shard_1252_1283 (n : ℕ) (hlo : 1252 ≤ n) (hhi : n ≤ 1283) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1267
  · exact shard_1252_1267 n hlo h
  · exact shard_1268_1283 n (by omega) hhi

private theorem shard_1284_1299 (n : ℕ) (hlo : 1284 ≤ n) (hhi : n ≤ 1299) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1284) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1285) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1286) (p := 643) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1287) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1288) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1289)
  · exact excludes_giuga (n := 1290) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1291)
  · exact excludes_giuga (n := 1292) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1293) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1294) (p := 647) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1295) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1296) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1297)
  · exact excludes_giuga (n := 1298) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1299) (p := 433) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1300_1314 (n : ℕ) (hlo : 1300 ≤ n) (hhi : n ≤ 1314) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1300) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1301)
  · exact excludes_giuga (n := 1302) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1303)
  · exact excludes_giuga (n := 1304) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1305) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1306) (p := 653) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1307)
  · exact excludes_giuga (n := 1308) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1309) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1310) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1311) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1312) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1313) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1314) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1284_1314 (n : ℕ) (hlo : 1284 ≤ n) (hhi : n ≤ 1314) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1299
  · exact shard_1284_1299 n hlo h
  · exact shard_1300_1314 n (by omega) hhi

private theorem shard_1252_1314 (n : ℕ) (hlo : 1252 ≤ n) (hhi : n ≤ 1314) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1283
  · exact shard_1252_1283 n hlo h
  · exact shard_1284_1314 n (by omega) hhi

private theorem shard_1315_1330 (n : ℕ) (hlo : 1315 ≤ n) (hhi : n ≤ 1330) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1315) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1316) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1317) (p := 439) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1318) (p := 659) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1319)
  · exact excludes_giuga (n := 1320) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1321)
  · exact excludes_giuga (n := 1322) (p := 661) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1323) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1324) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1325) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1326) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1327)
  · exact excludes_giuga (n := 1328) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1329) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1330) (p := 5) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1331_1345 (n : ℕ) (hlo : 1331 ≤ n) (hhi : n ≤ 1345) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1331) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1332) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1333) (p := 31) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1334) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1335) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1336) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1337) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1338) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1339) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1340) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1341) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1342) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1343) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1344) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1345) (p := 5) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1315_1345 (n : ℕ) (hlo : 1315 ≤ n) (hhi : n ≤ 1345) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1330
  · exact shard_1315_1330 n hlo h
  · exact shard_1331_1345 n (by omega) hhi

private theorem shard_1346_1361 (n : ℕ) (hlo : 1346 ≤ n) (hhi : n ≤ 1361) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1346) (p := 673) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1347) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1348) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1349) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1350) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1351) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1352) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1353) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1354) (p := 677) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1355) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1356) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1357) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1358) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1359) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1360) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1361)

private theorem shard_1362_1376 (n : ℕ) (hlo : 1362 ≤ n) (hhi : n ≤ 1376) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1362) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1363) (p := 29) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1364) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1365) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1366) (p := 683) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1367)
  · exact excludes_giuga (n := 1368) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1369) (p := 37) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1370) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1371) (p := 457) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1372) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1373)
  · exact excludes_giuga (n := 1374) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1375) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1376) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1346_1376 (n : ℕ) (hlo : 1346 ≤ n) (hhi : n ≤ 1376) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1361
  · exact shard_1346_1361 n hlo h
  · exact shard_1362_1376 n (by omega) hhi

private theorem shard_1315_1376 (n : ℕ) (hlo : 1315 ≤ n) (hhi : n ≤ 1376) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1345
  · exact shard_1315_1345 n hlo h
  · exact shard_1346_1376 n (by omega) hhi

private theorem shard_1252_1376 (n : ℕ) (hlo : 1252 ≤ n) (hhi : n ≤ 1376) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1314
  · exact shard_1252_1314 n hlo h
  · exact shard_1315_1376 n (by omega) hhi

private theorem shard_1377_1392 (n : ℕ) (hlo : 1377 ≤ n) (hhi : n ≤ 1392) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1377) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1378) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1379) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1380) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1381)
  · exact excludes_giuga (n := 1382) (p := 691) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1383) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1384) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1385) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1386) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1387) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1388) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1389) (p := 463) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1390) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1391) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1392) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1393_1408 (n : ℕ) (hlo : 1393 ≤ n) (hhi : n ≤ 1408) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1393) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1394) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1395) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1396) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1397) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1398) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1399)
  · exact excludes_giuga (n := 1400) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1401) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1402) (p := 701) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1403) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1404) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1405) (p := 281) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1406) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1407) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1408) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1377_1408 (n : ℕ) (hlo : 1377 ≤ n) (hhi : n ≤ 1408) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1392
  · exact shard_1377_1392 n hlo h
  · exact shard_1393_1408 n (by omega) hhi

private theorem shard_1409_1424 (n : ℕ) (hlo : 1409 ≤ n) (hhi : n ≤ 1424) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 1409)
  · exact excludes_giuga (n := 1410) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1411) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1412) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1413) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1414) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1415) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1416) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1417) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1418) (p := 709) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1419) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1420) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1421) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1422) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1423)
  · exact excludes_giuga (n := 1424) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1425_1439 (n : ℕ) (hlo : 1425 ≤ n) (hhi : n ≤ 1439) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1425) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1426) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1427)
  · exact excludes_giuga (n := 1428) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1429)
  · exact excludes_giuga (n := 1430) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1431) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1432) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1433)
  · exact excludes_giuga (n := 1434) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1435) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1436) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1437) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1438) (p := 719) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1439)

private theorem shard_1409_1439 (n : ℕ) (hlo : 1409 ≤ n) (hhi : n ≤ 1439) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1424
  · exact shard_1409_1424 n hlo h
  · exact shard_1425_1439 n (by omega) hhi

private theorem shard_1377_1439 (n : ℕ) (hlo : 1377 ≤ n) (hhi : n ≤ 1439) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1408
  · exact shard_1377_1408 n hlo h
  · exact shard_1409_1439 n (by omega) hhi

private theorem shard_1440_1455 (n : ℕ) (hlo : 1440 ≤ n) (hhi : n ≤ 1455) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1440) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1441) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1442) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1443) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1444) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1445) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1446) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1447)
  · exact excludes_giuga (n := 1448) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1449) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1450) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1451)
  · exact excludes_giuga (n := 1452) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1453)
  · exact excludes_giuga (n := 1454) (p := 727) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1455) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1456_1470 (n : ℕ) (hlo : 1456 ≤ n) (hhi : n ≤ 1470) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1456) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1457) (p := 31) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1458) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1459)
  · exact excludes_giuga (n := 1460) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1461) (p := 487) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1462) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1463) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1464) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1465) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1466) (p := 733) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1467) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1468) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1469) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1470) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1440_1470 (n : ℕ) (hlo : 1440 ≤ n) (hhi : n ≤ 1470) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1455
  · exact shard_1440_1455 n hlo h
  · exact shard_1456_1470 n (by omega) hhi

private theorem shard_1471_1486 (n : ℕ) (hlo : 1471 ≤ n) (hhi : n ≤ 1486) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 1471)
  · exact excludes_giuga (n := 1472) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1473) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1474) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1475) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1476) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1477) (p := 211) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1478) (p := 739) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1479) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1480) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1481)
  · exact excludes_giuga (n := 1482) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1483)
  · exact excludes_giuga (n := 1484) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1485) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1486) (p := 743) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1487_1501 (n : ℕ) (hlo : 1487 ≤ n) (hhi : n ≤ 1501) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 1487)
  · exact excludes_giuga (n := 1488) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1489)
  · exact excludes_giuga (n := 1490) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1491) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1492) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1493)
  · exact excludes_giuga (n := 1494) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1495) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1496) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1497) (p := 499) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1498) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1499)
  · exact excludes_giuga (n := 1500) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1501) (p := 19) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1471_1501 (n : ℕ) (hlo : 1471 ≤ n) (hhi : n ≤ 1501) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1486
  · exact shard_1471_1486 n hlo h
  · exact shard_1487_1501 n (by omega) hhi

private theorem shard_1440_1501 (n : ℕ) (hlo : 1440 ≤ n) (hhi : n ≤ 1501) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1470
  · exact shard_1440_1470 n hlo h
  · exact shard_1471_1501 n (by omega) hhi

private theorem shard_1377_1501 (n : ℕ) (hlo : 1377 ≤ n) (hhi : n ≤ 1501) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1439
  · exact shard_1377_1439 n hlo h
  · exact shard_1440_1501 n (by omega) hhi

private theorem shard_1252_1501 (n : ℕ) (hlo : 1252 ≤ n) (hhi : n ≤ 1501) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1376
  · exact shard_1252_1376 n hlo h
  · exact shard_1377_1501 n (by omega) hhi

private theorem shard_1002_1501 (n : ℕ) (hlo : 1002 ≤ n) (hhi : n ≤ 1501) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1251
  · exact shard_1002_1251 n hlo h
  · exact shard_1252_1501 n (by omega) hhi

private theorem shard_1502_1517 (n : ℕ) (hlo : 1502 ≤ n) (hhi : n ≤ 1517) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1502) (p := 751) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1503) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1504) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1505) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1506) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1507) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1508) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1509) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1510) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1511)
  · exact excludes_giuga (n := 1512) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1513) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1514) (p := 757) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1515) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1516) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1517) (p := 37) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1518_1533 (n : ℕ) (hlo : 1518 ≤ n) (hhi : n ≤ 1533) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1518) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1519) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1520) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1521) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1522) (p := 761) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1523)
  · exact excludes_giuga (n := 1524) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1525) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1526) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1527) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1528) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1529) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1530) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1531)
  · exact excludes_giuga (n := 1532) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1533) (p := 7) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1502_1533 (n : ℕ) (hlo : 1502 ≤ n) (hhi : n ≤ 1533) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1517
  · exact shard_1502_1517 n hlo h
  · exact shard_1518_1533 n (by omega) hhi

private theorem shard_1534_1549 (n : ℕ) (hlo : 1534 ≤ n) (hhi : n ≤ 1549) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1534) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1535) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1536) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1537) (p := 29) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1538) (p := 769) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1539) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1540) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1541) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1542) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1543)
  · exact excludes_giuga (n := 1544) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1545) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1546) (p := 773) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1547) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1548) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1549)

private theorem shard_1550_1564 (n : ℕ) (hlo : 1550 ≤ n) (hhi : n ≤ 1564) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1550) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1551) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1552) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1553)
  · exact excludes_giuga (n := 1554) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1555) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1556) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1557) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1558) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1559)
  · exact excludes_giuga (n := 1560) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1561) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1562) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1563) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1564) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1534_1564 (n : ℕ) (hlo : 1534 ≤ n) (hhi : n ≤ 1564) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1549
  · exact shard_1534_1549 n hlo h
  · exact shard_1550_1564 n (by omega) hhi

private theorem shard_1502_1564 (n : ℕ) (hlo : 1502 ≤ n) (hhi : n ≤ 1564) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1533
  · exact shard_1502_1533 n hlo h
  · exact shard_1534_1564 n (by omega) hhi

private theorem shard_1565_1580 (n : ℕ) (hlo : 1565 ≤ n) (hhi : n ≤ 1580) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1565) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1566) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1567)
  · exact excludes_giuga (n := 1568) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1569) (p := 523) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1570) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1571)
  · exact excludes_giuga (n := 1572) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1573) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1574) (p := 787) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1575) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1576) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1577) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1578) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1579)
  · exact excludes_giuga (n := 1580) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1581_1595 (n : ℕ) (hlo : 1581 ≤ n) (hhi : n ≤ 1595) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1581) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1582) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1583)
  · exact excludes_giuga (n := 1584) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1585) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1586) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1587) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1588) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1589) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1590) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1591) (p := 37) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1592) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1593) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1594) (p := 797) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1595) (p := 5) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1565_1595 (n : ℕ) (hlo : 1565 ≤ n) (hhi : n ≤ 1595) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1580
  · exact shard_1565_1580 n hlo h
  · exact shard_1581_1595 n (by omega) hhi

private theorem shard_1596_1611 (n : ℕ) (hlo : 1596 ≤ n) (hhi : n ≤ 1611) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1596) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1597)
  · exact excludes_giuga (n := 1598) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1599) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1600) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1601)
  · exact excludes_giuga (n := 1602) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1603) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1604) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1605) (p := 107) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1606) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1607)
  · exact excludes_giuga (n := 1608) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1609)
  · exact excludes_giuga (n := 1610) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1611) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1612_1626 (n : ℕ) (hlo : 1612 ≤ n) (hhi : n ≤ 1626) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1612) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1613)
  · exact excludes_giuga (n := 1614) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1615) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1616) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1617) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1618) (p := 809) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1619)
  · exact excludes_giuga (n := 1620) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1621)
  · exact excludes_giuga (n := 1622) (p := 811) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1623) (p := 541) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1624) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1625) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1626) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1596_1626 (n : ℕ) (hlo : 1596 ≤ n) (hhi : n ≤ 1626) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1611
  · exact shard_1596_1611 n hlo h
  · exact shard_1612_1626 n (by omega) hhi

private theorem shard_1565_1626 (n : ℕ) (hlo : 1565 ≤ n) (hhi : n ≤ 1626) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1595
  · exact shard_1565_1595 n hlo h
  · exact shard_1596_1626 n (by omega) hhi

private theorem shard_1502_1626 (n : ℕ) (hlo : 1502 ≤ n) (hhi : n ≤ 1626) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1564
  · exact shard_1502_1564 n hlo h
  · exact shard_1565_1626 n (by omega) hhi

private theorem shard_1627_1642 (n : ℕ) (hlo : 1627 ≤ n) (hhi : n ≤ 1642) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 1627)
  · exact excludes_giuga (n := 1628) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1629) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1630) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1631) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1632) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1633) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1634) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1635) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1636) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1637)
  · exact excludes_giuga (n := 1638) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1639) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1640) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1641) (p := 547) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1642) (p := 821) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1643_1658 (n : ℕ) (hlo : 1643 ≤ n) (hhi : n ≤ 1658) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1643) (p := 31) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1644) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1645) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1646) (p := 823) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1647) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1648) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1649) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1650) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1651) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1652) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1653) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1654) (p := 827) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1655) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1656) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1657)
  · exact excludes_giuga (n := 1658) (p := 829) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1627_1658 (n : ℕ) (hlo : 1627 ≤ n) (hhi : n ≤ 1658) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1642
  · exact shard_1627_1642 n hlo h
  · exact shard_1643_1658 n (by omega) hhi

private theorem shard_1659_1674 (n : ℕ) (hlo : 1659 ≤ n) (hhi : n ≤ 1674) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1659) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1660) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1661) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1662) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1663)
  · exact excludes_giuga (n := 1664) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1665) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1666) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1667)
  · exact excludes_giuga (n := 1668) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1669)
  · exact excludes_giuga (n := 1670) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1671) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1672) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1673) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1674) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1675_1689 (n : ℕ) (hlo : 1675 ≤ n) (hhi : n ≤ 1689) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1675) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1676) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1677) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1678) (p := 839) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1679) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1680) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1681) (p := 41) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1682) (p := 29) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1683) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1684) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1685) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1686) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1687) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1688) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1689) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1659_1689 (n : ℕ) (hlo : 1659 ≤ n) (hhi : n ≤ 1689) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1674
  · exact shard_1659_1674 n hlo h
  · exact shard_1675_1689 n (by omega) hhi

private theorem shard_1627_1689 (n : ℕ) (hlo : 1627 ≤ n) (hhi : n ≤ 1689) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1658
  · exact shard_1627_1658 n hlo h
  · exact shard_1659_1689 n (by omega) hhi

private theorem shard_1690_1705 (n : ℕ) (hlo : 1690 ≤ n) (hhi : n ≤ 1705) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1690) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1691) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1692) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1693)
  · exact excludes_giuga (n := 1694) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1695) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1696) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1697)
  · exact excludes_giuga (n := 1698) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1699)
  · exact excludes_giuga (n := 1700) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1701) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1702) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1703) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1704) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1705) (p := 11) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1706_1720 (n : ℕ) (hlo : 1706 ≤ n) (hhi : n ≤ 1720) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1706) (p := 853) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1707) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1708) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1709)
  · exact excludes_giuga (n := 1710) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1711) (p := 29) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1712) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1713) (p := 571) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1714) (p := 857) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1715) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1716) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1717) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1718) (p := 859) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1719) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1720) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1690_1720 (n : ℕ) (hlo : 1690 ≤ n) (hhi : n ≤ 1720) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1705
  · exact shard_1690_1705 n hlo h
  · exact shard_1706_1720 n (by omega) hhi

private theorem shard_1721_1736 (n : ℕ) (hlo : 1721 ≤ n) (hhi : n ≤ 1736) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 1721)
  · exact excludes_giuga (n := 1722) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1723)
  · exact excludes_giuga (n := 1724) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1725) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1726) (p := 863) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1727) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1728) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1729) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1730) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1731) (p := 577) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1732) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1733)
  · exact excludes_giuga (n := 1734) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1735) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1736) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1737_1751 (n : ℕ) (hlo : 1737 ≤ n) (hhi : n ≤ 1751) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1737) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1738) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1739) (p := 37) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1740) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1741)
  · exact excludes_giuga (n := 1742) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1743) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1744) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1745) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1746) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1747)
  · exact excludes_giuga (n := 1748) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1749) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1750) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1751) (p := 17) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1721_1751 (n : ℕ) (hlo : 1721 ≤ n) (hhi : n ≤ 1751) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1736
  · exact shard_1721_1736 n hlo h
  · exact shard_1737_1751 n (by omega) hhi

private theorem shard_1690_1751 (n : ℕ) (hlo : 1690 ≤ n) (hhi : n ≤ 1751) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1720
  · exact shard_1690_1720 n hlo h
  · exact shard_1721_1751 n (by omega) hhi

private theorem shard_1627_1751 (n : ℕ) (hlo : 1627 ≤ n) (hhi : n ≤ 1751) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1689
  · exact shard_1627_1689 n hlo h
  · exact shard_1690_1751 n (by omega) hhi

private theorem shard_1502_1751 (n : ℕ) (hlo : 1502 ≤ n) (hhi : n ≤ 1751) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1626
  · exact shard_1502_1626 n hlo h
  · exact shard_1627_1751 n (by omega) hhi

private theorem shard_1752_1767 (n : ℕ) (hlo : 1752 ≤ n) (hhi : n ≤ 1767) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1752) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1753)
  · exact excludes_giuga (n := 1754) (p := 877) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1755) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1756) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1757) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1758) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1759)
  · exact excludes_giuga (n := 1760) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1761) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1762) (p := 881) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1763) (p := 41) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1764) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1765) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1766) (p := 883) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1767) (p := 19) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1768_1783 (n : ℕ) (hlo : 1768 ≤ n) (hhi : n ≤ 1783) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1768) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1769) (p := 29) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1770) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1771) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1772) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1773) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1774) (p := 887) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1775) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1776) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1777)
  · exact excludes_giuga (n := 1778) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1779) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1780) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1781) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1782) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1783)

private theorem shard_1752_1783 (n : ℕ) (hlo : 1752 ≤ n) (hhi : n ≤ 1783) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1767
  · exact shard_1752_1767 n hlo h
  · exact shard_1768_1783 n (by omega) hhi

private theorem shard_1784_1799 (n : ℕ) (hlo : 1784 ≤ n) (hhi : n ≤ 1799) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1784) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1785) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1786) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1787)
  · exact excludes_giuga (n := 1788) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1789)
  · exact excludes_giuga (n := 1790) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1791) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1792) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1793) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1794) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1795) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1796) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1797) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1798) (p := 29) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1799) (p := 7) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1800_1814 (n : ℕ) (hlo : 1800 ≤ n) (hhi : n ≤ 1814) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1800) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1801)
  · exact excludes_giuga (n := 1802) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1803) (p := 601) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1804) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1805) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1806) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1807) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1808) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1809) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1810) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1811)
  · exact excludes_giuga (n := 1812) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1813) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1814) (p := 907) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1784_1814 (n : ℕ) (hlo : 1784 ≤ n) (hhi : n ≤ 1814) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1799
  · exact shard_1784_1799 n hlo h
  · exact shard_1800_1814 n (by omega) hhi

private theorem shard_1752_1814 (n : ℕ) (hlo : 1752 ≤ n) (hhi : n ≤ 1814) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1783
  · exact shard_1752_1783 n hlo h
  · exact shard_1784_1814 n (by omega) hhi

private theorem shard_1815_1830 (n : ℕ) (hlo : 1815 ≤ n) (hhi : n ≤ 1830) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1815) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1816) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1817) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1818) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1819) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1820) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1821) (p := 607) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1822) (p := 911) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1823)
  · exact excludes_giuga (n := 1824) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1825) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1826) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1827) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1828) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1829) (p := 31) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1830) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1831_1845 (n : ℕ) (hlo : 1831 ≤ n) (hhi : n ≤ 1845) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 1831)
  · exact excludes_giuga (n := 1832) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1833) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1834) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1835) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1836) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1837) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1838) (p := 919) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1839) (p := 613) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1840) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1841) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1842) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1843) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1844) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1845) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1815_1845 (n : ℕ) (hlo : 1815 ≤ n) (hhi : n ≤ 1845) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1830
  · exact shard_1815_1830 n hlo h
  · exact shard_1831_1845 n (by omega) hhi

private theorem shard_1846_1861 (n : ℕ) (hlo : 1846 ≤ n) (hhi : n ≤ 1861) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1846) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1847)
  · exact excludes_giuga (n := 1848) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1849) (p := 43) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1850) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1851) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1852) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1853) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1854) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1855) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1856) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1857) (p := 619) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1858) (p := 929) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1859) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1860) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1861)

private theorem shard_1862_1876 (n : ℕ) (hlo : 1862 ≤ n) (hhi : n ≤ 1876) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1862) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1863) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1864) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1865) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1866) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1867)
  · exact excludes_giuga (n := 1868) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1869) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1870) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1871)
  · exact excludes_giuga (n := 1872) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1873)
  · exact excludes_giuga (n := 1874) (p := 937) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1875) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1876) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1846_1876 (n : ℕ) (hlo : 1846 ≤ n) (hhi : n ≤ 1876) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1861
  · exact shard_1846_1861 n hlo h
  · exact shard_1862_1876 n (by omega) hhi

private theorem shard_1815_1876 (n : ℕ) (hlo : 1815 ≤ n) (hhi : n ≤ 1876) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1845
  · exact shard_1815_1845 n hlo h
  · exact shard_1846_1876 n (by omega) hhi

private theorem shard_1752_1876 (n : ℕ) (hlo : 1752 ≤ n) (hhi : n ≤ 1876) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1814
  · exact shard_1752_1814 n hlo h
  · exact shard_1815_1876 n (by omega) hhi

private theorem shard_1877_1892 (n : ℕ) (hlo : 1877 ≤ n) (hhi : n ≤ 1892) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact fun _ => (by norm_num : Nat.Prime 1877)
  · exact excludes_giuga (n := 1878) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1879)
  · exact excludes_giuga (n := 1880) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1881) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1882) (p := 941) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1883) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1884) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1885) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1886) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1887) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1888) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1889)
  · exact excludes_giuga (n := 1890) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1891) (p := 31) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1892) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1893_1907 (n : ℕ) (hlo : 1893 ≤ n) (hhi : n ≤ 1907) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1893) (p := 631) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1894) (p := 947) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1895) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1896) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1897) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1898) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1899) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1900) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1901)
  · exact excludes_giuga (n := 1902) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1903) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1904) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1905) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1906) (p := 953) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1907)

private theorem shard_1877_1907 (n : ℕ) (hlo : 1877 ≤ n) (hhi : n ≤ 1907) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1892
  · exact shard_1877_1892 n hlo h
  · exact shard_1893_1907 n (by omega) hhi

private theorem shard_1908_1923 (n : ℕ) (hlo : 1908 ≤ n) (hhi : n ≤ 1923) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1908) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1909) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1910) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1911) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1912) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1913)
  · exact excludes_giuga (n := 1914) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1915) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1916) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1917) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1918) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1919) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1920) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1921) (p := 17) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1922) (p := 31) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1923) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1924_1938 (n : ℕ) (hlo : 1924 ≤ n) (hhi : n ≤ 1938) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1924) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1925) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1926) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1927) (p := 41) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1928) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1929) (p := 643) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1930) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1931)
  · exact excludes_giuga (n := 1932) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1933)
  · exact excludes_giuga (n := 1934) (p := 967) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1935) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1936) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1937) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1938) (p := 3) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1908_1938 (n : ℕ) (hlo : 1908 ≤ n) (hhi : n ≤ 1938) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1923
  · exact shard_1908_1923 n hlo h
  · exact shard_1924_1938 n (by omega) hhi

private theorem shard_1877_1938 (n : ℕ) (hlo : 1877 ≤ n) (hhi : n ≤ 1938) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1907
  · exact shard_1877_1907 n hlo h
  · exact shard_1908_1938 n (by omega) hhi

private theorem shard_1939_1954 (n : ℕ) (hlo : 1939 ≤ n) (hhi : n ≤ 1954) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1939) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1940) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1941) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1942) (p := 971) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1943) (p := 29) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1944) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1945) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1946) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1947) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1948) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1949)
  · exact excludes_giuga (n := 1950) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1951)
  · exact excludes_giuga (n := 1952) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1953) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1954) (p := 977) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1955_1969 (n : ℕ) (hlo : 1955 ≤ n) (hhi : n ≤ 1969) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1955) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1956) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1957) (p := 19) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1958) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1959) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1960) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1961) (p := 37) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1962) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1963) (p := 13) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1964) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1965) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1966) (p := 983) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1967) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1968) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1969) (p := 11) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1939_1969 (n : ℕ) (hlo : 1939 ≤ n) (hhi : n ≤ 1969) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1954
  · exact shard_1939_1954 n hlo h
  · exact shard_1955_1969 n (by omega) hhi

private theorem shard_1970_1985 (n : ℕ) (hlo : 1970 ≤ n) (hhi : n ≤ 1985) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1970) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1971) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1972) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1973)
  · exact excludes_giuga (n := 1974) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1975) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1976) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1977) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1978) (p := 23) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1979)
  · exact excludes_giuga (n := 1980) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1981) (p := 7) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1982) (p := 991) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1983) (p := 661) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1984) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1985) (p := 5) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1986_2000 (n : ℕ) (hlo : 1986 ≤ n) (hhi : n ≤ 2000) :
    IsGiugaMatch n → n.Prime := by
  interval_cases n
  · exact excludes_giuga (n := 1986) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1987)
  · exact excludes_giuga (n := 1988) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1989) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1990) (p := 5) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1991) (p := 11) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1992) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1993)
  · exact excludes_giuga (n := 1994) (p := 997) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1995) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact excludes_giuga (n := 1996) (p := 2) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1997)
  · exact excludes_giuga (n := 1998) (p := 3) (by decide) (by norm_num) (by decide) (by decide)
  · exact fun _ => (by norm_num : Nat.Prime 1999)
  · exact excludes_giuga (n := 2000) (p := 2) (by decide) (by norm_num) (by decide) (by decide)

private theorem shard_1970_2000 (n : ℕ) (hlo : 1970 ≤ n) (hhi : n ≤ 2000) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1985
  · exact shard_1970_1985 n hlo h
  · exact shard_1986_2000 n (by omega) hhi

private theorem shard_1939_2000 (n : ℕ) (hlo : 1939 ≤ n) (hhi : n ≤ 2000) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1969
  · exact shard_1939_1969 n hlo h
  · exact shard_1970_2000 n (by omega) hhi

private theorem shard_1877_2000 (n : ℕ) (hlo : 1877 ≤ n) (hhi : n ≤ 2000) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1938
  · exact shard_1877_1938 n hlo h
  · exact shard_1939_2000 n (by omega) hhi

private theorem shard_1752_2000 (n : ℕ) (hlo : 1752 ≤ n) (hhi : n ≤ 2000) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1876
  · exact shard_1752_1876 n hlo h
  · exact shard_1877_2000 n (by omega) hhi

private theorem shard_1502_2000 (n : ℕ) (hlo : 1502 ≤ n) (hhi : n ≤ 2000) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1751
  · exact shard_1502_1751 n hlo h
  · exact shard_1752_2000 n (by omega) hhi

private theorem shard_1002_2000 (n : ℕ) (hlo : 1002 ≤ n) (hhi : n ≤ 2000) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1501
  · exact shard_1002_1501 n hlo h
  · exact shard_1502_2000 n (by omega) hhi

private theorem shard_2_2000 (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 2000) :
    IsGiugaMatch n → n.Prime := by
  by_cases h : n ≤ 1001
  · exact shard_2_1001 n hlo h
  · exact shard_1002_2000 n (by omega) hhi

theorem giuga_composite_2000_ok : AgohGiugaDag.Specs.GiugaCompositeShard2000Spec :=
  shard_2_2000

end AgohGiugaDag.GiugaCompositeShard2000
