import ExplicitMertensDag.Specs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
namespace ExplicitMertensDag.SmallNExplicitMertensShard
open ExplicitMertensDag.Specs

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private def primeTable : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
  53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
  127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
  199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293]

private theorem prime_table (k : ℕ) (hk : k ≤ 299) :
    Nat.Prime k ↔ k ∈ primeTable := by
  interval_cases k <;> norm_num [primeTable]

private def productPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
    let t := productPair n
    if n + 1 ∈ primeTable then (t.1 * n, t.2 * (n + 1)) else t

private theorem rational_cast (n : ℕ) (hn : n ≤ 299) :
    ((productPair n).1 : ℝ) / ((productPair n).2 : ℝ) = mertensProd n := by
  have hform (m : ℕ) : mertensProd m = ∏ k ∈ Finset.range (m + 1),
      (if Nat.Prime k then (1 : ℝ) - 1 / (k : ℝ) else 1) := by
    unfold mertensProd
    have hfilter : (Finset.Icc 2 m).filter Nat.Prime =
        (Finset.range (m + 1)).filter Nat.Prime := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hk⟩, hp⟩
        exact ⟨Nat.lt_succ_of_le hk, hp⟩
      · rintro ⟨hk, hp⟩
        exact ⟨⟨hp.two_le, Nat.le_of_lt_succ hk⟩, hp⟩
    rw [hfilter, Finset.prod_filter]
  simp only [hform]
  induction n with
  | zero => simp [productPair]
  | succ n ih =>
    rw [Finset.prod_range_succ (n := n + 1), ← ih (by omega)]
    by_cases hp : Nat.Prime (n + 1)
    · have hfactor := (prime_table (n + 1) hn).mp hp
      rw [productPair, ite_eq_left hfactor, ite_eq_left hp]
      change (((productPair n).1 * n : ℕ) : ℝ) / (((productPair n).2 * (n + 1) : ℕ) : ℝ) = _
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
      have hn' : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
      congr 1
      apply (eq_sub_iff_add_eq).2
      rw [← add_div, ← Nat.cast_one, ← Nat.cast_add, div_self hn']
      norm_num
    · have hfactor := (prime_table (n + 1) hn).not.mp hp
      rw [productPair, ite_eq_right hfactor, ite_eq_right hp, mul_one]

private theorem antitone_product (a b : ℕ) (hab : a ≤ b) : mertensProd b ≤ mertensProd a := by
  unfold mertensProd
  apply Finset.prod_le_prod_of_subset_of_le_one₀
  · intro k hk
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans hab⟩, hp⟩
  · intro k hk
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    exact sub_nonneg.mpr ((div_le_iff₀ hkpos).2 (by linarith))
  · intro k _ _
    exact sub_le_self _ (div_nonneg zero_le_one (Nat.cast_nonneg _))

private theorem cert2 : (1/2 : ℝ) ≤ mertensProd 2 ∧ mertensProd 2 ≤ (1/2 : ℝ) := by
  have hc : productPair 2 = (1, 2) := rfl
  rw [← rational_cast 2 (by omega), hc]
  norm_num

private theorem cert4 : (333/1000 : ℝ) ≤ mertensProd 4 ∧ mertensProd 4 ≤ (334/1000 : ℝ) := by
  have hc : productPair 4 = (2, 6) := rfl
  rw [← rational_cast 4 (by omega), hc]
  norm_num

private theorem cert8 : (228/1000 : ℝ) ≤ mertensProd 8 ∧ mertensProd 8 ≤ (229/1000 : ℝ) := by
  have hc : productPair 8 = (48, 210) := rfl
  rw [← rational_cast 8 (by omega), hc]
  norm_num

private theorem cert16 : (191/1000 : ℝ) ≤ mertensProd 16 ∧ mertensProd 16 ≤ (192/1000 : ℝ) := by
  have hc : productPair 16 = (5760, 30030) := rfl
  rw [← rational_cast 16 (by omega), hc]
  norm_num

private theorem cert32 : (152/1000 : ℝ) ≤ mertensProd 32 ∧ mertensProd 32 ≤ (153/1000 : ℝ) := by
  have hc : productPair 32 = (30656102400, 200560490130) := rfl
  rw [← rational_cast 32 (by omega), hc]
  norm_num

private theorem cert64 : (131/1000 : ℝ) ≤ mertensProd 64 ∧ mertensProd 64 ≤ (132/1000 : ℝ) := by
  have hc : productPair 64 = (15433667505888952320000, 117288381359406970983270) := rfl
  rw [← rational_cast 64 (by omega), hc]
  norm_num

private theorem cert128 : (113/1000 : ℝ) ≤ mertensProd 128 ∧ mertensProd 128 ≤ (114/1000 : ℝ) := by
  have hc : productPair 128 = (457113799779024397631923156892323078471680000000, 4014476939333036189094441199026045136645885247730) := rfl
  rw [← rational_cast 128 (by omega), hc]
  norm_num

private theorem cert256 : (100/1000 : ℝ) ≤ mertensProd 256 ∧ mertensProd 256 ≤ (101/1000 : ℝ) := by
  have hc : productPair 256 = (6449338146298816039189204226752375763972945771408415527222676870616270485927336345600000000000000000, 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230) := rfl
  rw [← rational_cast 256 (by omega), hc]
  norm_num

private theorem cert299 : (97/1000 : ℝ) ≤ mertensProd 299 ∧ mertensProd 299 ≤ (98/1000 : ℝ) := by
  have hc : productPair 299 = (199183810352246363281298161307406241615727304265109178959521185026814655750567809261101820844588400640000000000000000000, 2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959427210) := rfl
  rw [← rational_cast 299 (by omega), hc]
  norm_num

private theorem gamma_exp_bounds :
    (1 / 2 : ℝ) ≤ Real.exp (-Real.eulerMascheroniConstant) ∧
      Real.exp (-Real.eulerMascheroniConstant) ≤ 16 / 25 := by
  constructor
  · have h : Real.eulerMascheroniConstant ≤ Real.log 2 :=
      Real.eulerMascheroniConstant_lt_two_thirds.le.trans
        ((show (2 / 3 : ℝ) ≤ 0.6931471803 by norm_num).trans Real.log_two_gt_d9.le)
    have he := Real.exp_le_exp.mpr (neg_le_neg h)
    rw [Real.exp_neg (Real.log 2), Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
    simpa only [one_div] using he
  · have h : (25 / 16 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant := calc
      _ = (1 / 4 + 1 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp (1 / 4)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) 2
      _ = Real.exp (1 / 2) := by rw [pow_two, ← Real.exp_add]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr Real.one_half_lt_eulerMascheroniConstant.le
    rw [Real.exp_neg]
    have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 25 / 16) h
    norm_num at hi
    simpa only [one_div] using hi

private theorem interval (N a b j : ℕ) (lo hi : ℝ)
    (ha : a ≤ N) (hb : N ≤ b) (hjpos : 0 < j) (hj : 2 ^ j ≤ N) (hj' : N ≤ 2 ^ (j + 1))
    (hlo : lo ≤ mertensProd b) (hhi : mertensProd a ≤ hi)
    (hlo₀ : 0 ≤ lo) (hhi₀ : 0 ≤ hi)
    (hleft : (16 / 25 : ℝ) ≤ lo * ((69 / 100 : ℝ) * j) + 1 / ((7 / 10 : ℝ) * (j + 1)))
    (hright : hi * ((7 / 10 : ℝ) * (j + 1)) ≤ 1 / 2 + 1 / ((7 / 10 : ℝ) * (j + 1))) :
    |mertensProd N - Real.exp (-Real.eulerMascheroniConstant) / Real.log (N : ℝ)| ≤
      1 / (Real.log (N : ℝ)) ^ 2 := by
  let L := Real.log (N : ℝ)
  let B := (7 / 10 : ℝ) * (j + 1)
  let z := Real.exp (-Real.eulerMascheroniConstant)
  change 16 / 25 ≤ lo * ((69 / 100 : ℝ) * j) + 1 / B at hleft
  change hi * B ≤ 1 / 2 + 1 / B at hright
  have hjreal : (2 : ℝ) ^ j ≤ (N : ℝ) := by exact_mod_cast hj
  have hjreal' : (N : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hj'
  have hNj : 0 < (N : ℝ) := (pow_pos (by norm_num : (0 : ℝ) < 2) j).trans_le hjreal
  have hLlo : (69 / 100 : ℝ) * j ≤ L := by
    have h := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) j) hjreal
    rw [Real.log_pow] at h
    have hlog : (69 / 100 : ℝ) ≤ Real.log 2 :=
      (by norm_num : (69 / 100 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
    simpa only [mul_comm] using (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)).trans h
  have hLhi : L ≤ B := by
    have h := Real.log_le_log hNj hjreal'
    rw [Real.log_pow] at h
    have hlog : Real.log 2 ≤ (7 / 10 : ℝ) :=
      Real.log_two_lt_d9.le.trans (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (j + 1))
    simpa only [B, Nat.cast_add, Nat.cast_one, mul_comm] using h.trans hmul
  have hLpos : 0 < L := by
    apply Real.log_pos
    have hp : (1 : ℝ) < (2 : ℝ) ^ j := one_lt_pow₀ (by norm_num) hjpos.ne'
    exact hp.trans_le hjreal
  have hinv := one_div_le_one_div_of_le hLpos hLhi
  have hp₁ := hlo.trans (antitone_product N b hb)
  have hp₂ := (antitone_product a N ha).trans hhi
  have hprodLo := mul_le_mul hp₁ hLlo
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 69 / 100) (Nat.cast_nonneg j)) (hlo₀.trans hp₁)
  have hprodHi := mul_le_mul hp₂ hLhi hLpos.le hhi₀
  have hscaled : |mertensProd N * L - z| ≤ 1 / L := by
    have ⟨hzlo, hzhi⟩ := gamma_exp_bounds
    change 1 / 2 ≤ z at hzlo
    change z ≤ 16 / 25 at hzhi
    apply abs_le.2
    constructor
    · linarith only [hzhi, hprodLo, hleft, hinv]
    · linarith only [hzlo, hprodHi, hright, hinv]
  change |mertensProd N - z / L| ≤ 1 / L ^ 2
  have h : |mertensProd N - z / L| * L ≤ 1 / L := by
    have heq : (mertensProd N - z / L) * L = mertensProd N * L - z := by
      rw [sub_mul, div_mul_cancel₀ _ hLpos.ne']
    simpa only [← heq, abs_mul, abs_of_pos hLpos] using hscaled
  simpa only [div_div, pow_two] using (le_div_iff₀ hLpos).2 h

theorem small_n_mertens_shard_ok : SmallNExplicitMertensShardSpec := by
  intro N hN h299
  have cases : (2 ≤ N ∧ N ≤ 4) ∨ (4 ≤ N ∧ N ≤ 8) ∨ (8 ≤ N ∧ N ≤ 16) ∨ (16 ≤ N ∧ N ≤ 32) ∨ (32 ≤ N ∧ N ≤ 64) ∨ (64 ≤ N ∧ N ≤ 128) ∨ (128 ≤ N ∧ N ≤ 256) ∨ (256 ≤ N ∧ N ≤ 299) := by omega
  rcases cases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact interval N 2 4 1 (333/1000) (1/2) ha hb (by norm_num)
      (by norm_num; omega) (by norm_num; omega) cert4.1 cert2.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact interval N 4 8 2 (228/1000) (334/1000) ha hb (by norm_num)
      (by norm_num; omega) (by norm_num; omega) cert8.1 cert4.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact interval N 8 16 3 (191/1000) (229/1000) ha hb (by norm_num)
      (by norm_num; omega) (by norm_num; omega) cert16.1 cert8.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact interval N 16 32 4 (152/1000) (192/1000) ha hb (by norm_num)
      (by norm_num; omega) (by norm_num; omega) cert32.1 cert16.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact interval N 32 64 5 (131/1000) (153/1000) ha hb (by norm_num)
      (by norm_num; omega) (by norm_num; omega) cert64.1 cert32.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact interval N 64 128 6 (113/1000) (132/1000) ha hb (by norm_num)
      (by norm_num; omega) (by norm_num; omega) cert128.1 cert64.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact interval N 128 256 7 (100/1000) (114/1000) ha hb (by norm_num)
      (by norm_num; omega) (by norm_num; omega) cert256.1 cert128.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact interval N 256 299 8 (97/1000) (101/1000) ha hb (by norm_num)
      (by norm_num; omega) (by norm_num; omega) cert299.1 cert256.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
#print axioms small_n_mertens_shard_ok
end ExplicitMertensDag.SmallNExplicitMertensShard
