import Goldbach.V61CubeRootCriterion
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Goldbach

def MidpointCertificate (half modulus d : ℕ) : Prop :=
  let a := half - d
  let b := half + d
  1 < a ∧ a.Coprime modulus ∧ b.Coprime modulus ∧ a.Coprime (2 * half) ∧
    a.sqrt ^ 2 ≠ a ∧ b.sqrt ^ 2 ≠ b ∧ (2 * d) ^ 25 < (2 * half) ^ 23

private instance (half modulus d : ℕ) : Decidable (MidpointCertificate half modulus d) := by
  unfold MidpointCertificate
  infer_instance

private theorem lt_rpow_of_pow25_lt_pow23 {d n : ℕ} (h : d ^ 25 < n ^ 23) :
    (d : ℝ) < (n : ℝ) ^ ((23 : ℝ) / 25) := by
  have hc : (d : ℝ) ^ (25 : ℕ) < (n : ℝ) ^ (23 : ℕ) := by exact_mod_cast h
  have hp : ((n : ℝ) ^ ((23 : ℝ) / 25)) ^ (25 : ℕ) = (n : ℝ) ^ (23 : ℕ) := by
    rw [← Real.rpow_natCast _ 25, ← Real.rpow_natCast _ 23, ← Real.rpow_mul (by positivity)]
    norm_num
  by_contra! hn
  exact (not_le_of_gt (hc.trans_eq hp.symm)) (pow_le_pow_left₀ (by positivity) hn 25)


private theorem primes_below_five (p : ℕ) (hp : p.Prime) (hlt : p < 5) : p ∣ 6 := by
  have hp2 := hp.two_le
  interval_cases p <;> norm_num at hp ⊢

private theorem primes_below_seven (p : ℕ) (hp : p.Prime) (hlt : p < 7) : p ∣ 30 := by
  have hp2 := hp.two_le
  interval_cases p <;> norm_num at hp ⊢


/-- Search for arithmetic witnesses using only exact natural-number operations. -/
private def checkBand (start count modulus maxD : ℕ) : Bool :=
  (List.range' start count).all fun half =>
    (List.range (maxD + 1)).any fun d => decide (MidpointCertificate half modulus d)

private theorem exists_certificate_of_checkBand {start count modulus maxD half : ℕ}
    (h : checkBand start count modulus maxD = true)
    (hlo : start ≤ half) (hhi : half < start + count) :
    ∃ d : ℕ, d ≤ maxD ∧ MidpointCertificate half modulus d := by
  unfold checkBand at h
  have hm : half ∈ List.range' start count := List.mem_range'_1.2 ⟨hlo, hhi⟩
  obtain ⟨d, hd, hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp h half hm)
  exact ⟨d, by have := List.mem_range.mp hd; omega, of_decide_eq_true hc⟩

theorem midpoint_of_certificate {half modulus q d maxD : ℕ}
    (h : MidpointCertificate half modulus d) (hd : d ≤ maxD)
    (hq : 0 < q) (hsize : 2 * half < q ^ 3) (h6 : 6 ∣ modulus)
    (hmod : ∀ p : ℕ, p.Prime → p < q → p ∣ modulus) :
    ∃ a b : ℕ, a ≤ b ∧ 1 < a ∧ 1 < b ∧ GoodPair (2 * half) a b ∧
      (a * b).Coprime 6 ∧ AlmostPrime 2 a ∧ AlmostPrime 2 b ∧
      bigOmega (a * b) ≤ 4 ∧ b - a ≤ 2 * maxD ∧
      ((b - a : ℕ) : ℝ) < ((2 * half : ℕ) : ℝ) ^ ((23 : ℝ) / 25) := by
  let a := half - d
  let b := half + d
  change 1 < a ∧ a.Coprime modulus ∧ b.Coprime modulus ∧ a.Coprime (2 * half) ∧
    a.sqrt ^ 2 ≠ a ∧ b.sqrt ^ 2 ≠ b ∧ (2 * d) ^ 25 < (2 * half) ^ 23 at h
  rcases h with ⟨ha, haMod, hbMod, haSum, haNs, hbNs, hpow⟩
  have hb : 1 < b := by dsimp [a, b] at ha ⊢; omega
  have hab : a ≤ b := by dsimp [a, b]; omega
  have hsum : a + b = 2 * half := by dsimp [a, b] at ha ⊢; omega
  have hdist : b - a = 2 * d := by dsimp [a, b] at ha ⊢; omega
  have haCube : a < q ^ 3 := by omega
  have hbCube : b < q ^ 3 := by omega
  obtain ⟨hgood, haP₂, hbP₂, hcount⟩ := midpoint_goodPair_P2_P2_of_cubeRoot
    ha hb hsum hq haCube hbCube hmod haMod hbMod haSum haNs hbNs
  have hab6 : (a * b).Coprime 6 := Nat.coprime_mul_iff_left.mpr
    ⟨haMod.coprime_dvd_right h6, hbMod.coprime_dvd_right h6⟩
  refine ⟨a, b, hab, ha, hb, hgood, hab6, haP₂, hbP₂, hcount, ?_, ?_⟩
  · omega
  · rw [hdist]
    exact lt_rpow_of_pow25_lt_pow23 hpow

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1000000 in
private theorem checkTierOne : checkBand 8 54 6 12 = true := by decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1000000 in
private theorem checkTierTwo : checkBand 62 109 30 24 = true := by decide +kernel

/-- The first two tiers of V61, including both endpoints and the exact midpoint exponent. -/
theorem midpoint_P2_P2_le_340 {n : ℕ} (he : Even n) (hlo : 16 ≤ n) (hhi : n ≤ 340) :
    ∃ a b : ℕ, a ≤ b ∧ 1 < a ∧ 1 < b ∧ GoodPair n a b ∧ (a * b).Coprime 6 ∧
      AlmostPrime 2 a ∧ AlmostPrime 2 b ∧ bigOmega (a * b) ≤ 4 ∧
      b - a ≤ (if n ≤ 122 then 24 else 48) ∧
      ((b - a : ℕ) : ℝ) < (n : ℝ) ^ ((23 : ℝ) / 25) := by
  obtain ⟨half, hhalf⟩ := he
  rw [show n = 2 * half by omega] at hlo hhi ⊢
  by_cases h : 2 * half ≤ 122
  · obtain ⟨d, hd, hc⟩ := exists_certificate_of_checkBand (half := half) checkTierOne (by omega) (by omega)
    simpa only [if_pos h] using
      (midpoint_of_certificate hc hd (q := 5) (by decide) (by omega) (by decide) primes_below_five)
  · obtain ⟨d, hd, hc⟩ := exists_certificate_of_checkBand (half := half) checkTierTwo (by omega) (by omega)
    simpa only [if_neg h] using
      (midpoint_of_certificate hc hd (q := 7) (by decide) (by omega) (by decide) primes_below_seven)


private def rowValid (half : ℕ) (row : ℕ × ℕ × ℕ) : Prop :=
  let a := half - row.1
  let b := half + row.1
  let ka := row.2.1
  let kb := row.2.2
  row.1 ≤ 54 ∧ 1 < a ∧ a.Coprime 2310 ∧ b.Coprime 2310 ∧ a.Coprime (2 * half) ∧
    ka * ka < a ∧ a < (ka + 1) * (ka + 1) ∧ kb * kb < b ∧ b < (kb + 1) * (kb + 1)

private instance (half : ℕ) (row : ℕ × ℕ × ℕ) : Decidable (rowValid half row) := by
  unfold rowValid
  infer_instance

private def checkRows (half : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | row :: rest => decide (rowValid half row) && checkRows (half + 1) rest

private theorem row_of_checkRows {start half : ℕ} {rows : List (ℕ × ℕ × ℕ)}
    (h : checkRows start rows = true) (hlo : start ≤ half) (hhi : half < start + rows.length) :
    ∃ row, rowValid half row := by
  induction rows generalizing start with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hhi
    omega
  | cons row rest ih =>
    simp only [checkRows, Bool.and_eq_true] at h
    by_cases he : half = start
    · subst half
      exact ⟨row, of_decide_eq_true h.1⟩
    · simp only [List.length_cons] at hhi
      exact ih h.2 (by omega) (by omega)

private theorem certificate_of_row {half : ℕ} (hlo : 171 ≤ half)
    {row : ℕ × ℕ × ℕ} (h : rowValid half row) :
    ∃ d : ℕ, d ≤ 54 ∧ MidpointCertificate half 2310 d := by
  rcases h with ⟨hd, ha, hma, hmb, hpair, hala, haha, halb, hahb⟩
  refine ⟨row.1, hd, ha, hma, hmb, hpair, ?_, ?_, ?_⟩
  · exact ne_sq_of_strict_sq_bracket (by simpa only [pow_two] using hala)
      (by simpa only [pow_two] using haha)
  · exact ne_sq_of_strict_sq_bracket (by simpa only [pow_two] using halb)
      (by simpa only [pow_two] using hahb)
  · calc
      (2 * row.1) ^ 25 ≤ (108 : ℕ) ^ 25 := Nat.pow_le_pow_left (by omega) _
      _ < (342 : ℕ) ^ 23 := by decide
      _ ≤ (2 * half) ^ 23 := Nat.pow_le_pow_left (by omega) _


set_option maxRecDepth 2400 in
private theorem rows171_valid : checkRows 171
    [(8, 12, 13), (9, 12, 13), (6, 12, 13), (7, 12, 13), (18, 12, 13), (3, 13, 13), (4, 13, 13),
     (15, 12, 13), (12, 12, 13), (1, 13, 13), (18, 12, 14), (9, 13, 13), (10, 13, 13), (27, 12, 14),
     (6, 13, 13), (5, 13, 13), (6, 13, 13), (9, 13, 14), (8, 13, 14), (9, 13, 14), (42, 12, 15),
     (1, 13, 13), (30, 12, 14), (3, 13, 14), (2, 13, 14), (3, 13, 14), (24, 13, 14), (1, 14, 14),
     (42, 12, 15), (21, 13, 14), (10, 13, 14), (9, 13, 14), (24, 13, 15), (7, 14, 14), (6, 14, 14),
     (15, 13, 14), (14, 13, 14), (15, 13, 14), (12, 14, 14), (11, 14, 14), (12, 14, 14), (15, 14, 15),
     (14, 14, 15), (15, 14, 15), (18, 14, 15), (5, 14, 14), (6, 14, 14), (21, 14, 15), (8, 14, 15),
     (9, 14, 15), (30, 13, 15), (1, 14, 14), (24, 14, 15), (3, 14, 15), (2, 14, 15), (3, 14, 15),
     (6, 14, 15), (1, 15, 15), (18, 14, 15), (3, 15, 15), (2, 15, 15), (9, 14, 15), (6, 15, 15),
     (5, 15, 15), (6, 15, 15), (3, 15, 15), (4, 15, 15), (9, 15, 15), (12, 15, 15), (1, 15, 15),
     (30, 14, 16), (9, 15, 15)] = true := by rfl

set_option maxRecDepth 2400 in
private theorem rows243_valid : checkRows 243
    [(4, 15, 15), (3, 15, 15), (6, 15, 15), (5, 15, 15), (24, 14, 16), (9, 15, 16), (2, 15, 15),
     (21, 15, 16), (12, 15, 16), (5, 15, 16), (24, 15, 16), (3, 15, 16), (8, 15, 16), (15, 15, 16),
     (6, 15, 16), (11, 15, 16), (12, 15, 16), (3, 16, 16), (10, 15, 16), (15, 15, 16), (6, 16, 16),
     (7, 16, 16), (18, 15, 16), (3, 16, 16), (4, 16, 16), (39, 15, 17), (12, 16, 16), (1, 16, 16),
     (42, 15, 17), (9, 16, 16), (4, 16, 16), (3, 16, 16), (6, 16, 16), (5, 16, 16), (6, 16, 16),
     (15, 16, 17), (2, 16, 16), (3, 16, 16), (12, 16, 17), (1, 16, 16), (54, 15, 18), (15, 16, 17),
     (8, 16, 17), (45, 15, 18), (6, 16, 17), (5, 16, 17), (18, 16, 17), (9, 16, 17), (8, 16, 17),
     (15, 16, 17), (24, 16, 17), (13, 16, 17), (12, 16, 17), (3, 17, 17), (14, 16, 17), (15, 16, 17),
     (18, 16, 17), (7, 17, 17), (30, 16, 18), (9, 17, 17), (4, 17, 17), (27, 16, 18), (6, 17, 17),
     (7, 17, 17), (24, 16, 18), (9, 17, 17), (2, 17, 17), (3, 17, 17), (12, 17, 17), (1, 17, 17),
     (36, 16, 18), (3, 17, 17)] = true := by rfl

set_option maxRecDepth 2400 in
private theorem rows315_valid : checkRows 315
    [(2, 17, 17), (33, 16, 18), (6, 17, 17), (5, 17, 17), (12, 17, 18), (3, 17, 17), (10, 17, 18),
     (9, 17, 18), (24, 17, 18), (7, 17, 18), (12, 17, 18), (27, 17, 18), (4, 17, 18), (21, 17, 18),
     (18, 17, 18), (7, 17, 18), (18, 17, 18), (15, 17, 18), (16, 17, 18), (3, 18, 18), (12, 17, 18),
     (13, 17, 18), (30, 17, 19), (15, 17, 18), (8, 18, 18), (9, 18, 18), (18, 17, 18), (5, 18, 18),
     (6, 18, 18), (33, 17, 19), (8, 18, 18), (33, 17, 19), (30, 17, 19), (1, 18, 18), (18, 18, 19),
     (3, 18, 18), (2, 18, 18), (15, 18, 19), (6, 18, 18), (5, 18, 18), (18, 18, 19), (3, 18, 18),
     (10, 18, 19), (9, 18, 19), (42, 17, 20), (7, 18, 19), (12, 18, 19), (15, 18, 19), (4, 18, 19),
     (15, 18, 19), (12, 18, 19), (7, 18, 19), (30, 18, 19), (9, 18, 19), (10, 18, 19), (3, 19, 19),
     (12, 18, 19), (5, 19, 19), (6, 19, 19), (15, 18, 19), (2, 19, 19), (3, 19, 19), (24, 18, 20),
     (1, 19, 19), (12, 19, 19), (3, 19, 19), (2, 19, 19), (9, 19, 19), (6, 19, 19), (5, 19, 19),
     (6, 19, 19), (3, 19, 19)] = true := by rfl

set_option maxRecDepth 2400 in
private theorem rows387_valid : checkRows 387
    [(4, 19, 19), (9, 19, 19), (12, 19, 20), (1, 19, 19), (12, 19, 20), (9, 19, 20), (4, 19, 19),
     (3, 19, 19), (6, 19, 20), (5, 19, 20), (6, 19, 20), (21, 19, 20), (2, 19, 20), (3, 19, 20),
     (18, 19, 20), (1, 20, 20), (6, 19, 20), (15, 19, 20), (4, 20, 20), (3, 20, 20), (24, 19, 20),
     (11, 19, 20), (12, 19, 20), (9, 20, 20), (8, 20, 20), (9, 20, 20), (24, 19, 20), (5, 20, 20),
     (6, 20, 20), (15, 20, 20), (14, 20, 20), (15, 20, 20), (18, 20, 20), (1, 20, 20), (12, 20, 20),
     (21, 20, 21), (14, 20, 20), (15, 20, 20), (6, 20, 20), (5, 20, 20), (6, 20, 20), (9, 20, 20),
     (8, 20, 20), (9, 20, 20), (12, 20, 21), (1, 20, 20), (24, 20, 21), (3, 20, 20), (2, 20, 20),
     (3, 20, 20), (6, 20, 21), (1, 20, 20), (18, 20, 21), (3, 20, 21), (2, 20, 21), (21, 20, 21),
     (6, 20, 21), (5, 20, 21), (12, 20, 21), (3, 21, 21), (10, 20, 21), (9, 20, 21), (12, 20, 21),
     (7, 21, 21), (12, 20, 21), (9, 21, 21), (4, 21, 21), (33, 20, 22), (6, 21, 21), (7, 21, 21),
     (24, 20, 21), (9, 21, 21)] = true := by rfl

set_option maxRecDepth 2400 in
private theorem rows459_valid : checkRows 459
    [(2, 21, 21), (3, 21, 21), (18, 21, 21), (1, 21, 21), (24, 20, 22), (3, 21, 21), (2, 21, 21),
     (27, 20, 22), (24, 21, 22), (11, 21, 21), (12, 21, 21), (9, 21, 21), (8, 21, 21), (9, 21, 21),
     (6, 21, 21), (7, 21, 21), (12, 21, 22), (15, 21, 22), (10, 21, 22), (15, 21, 22), (12, 21, 22),
     (1, 21, 21), (18, 21, 22), (21, 21, 22), (4, 21, 22), (3, 21, 22), (6, 21, 22), (5, 21, 22),
     (6, 21, 22), (21, 21, 22), (2, 22, 22), (3, 22, 22), (12, 21, 22), (1, 22, 22), (6, 22, 22),
     (15, 21, 22), (4, 22, 22), (3, 22, 22), (6, 22, 22), (5, 22, 22), (42, 21, 23), (9, 22, 22),
     (2, 22, 22), (21, 21, 22), (24, 21, 22), (5, 22, 22), (18, 22, 22), (3, 22, 22), (14, 22, 22),
     (15, 22, 22), (18, 22, 22), (11, 22, 22), (12, 22, 22), (9, 22, 22), (10, 22, 22), (27, 22, 23),
     (6, 22, 22), (7, 22, 22), (24, 22, 23), (9, 22, 22), (28, 22, 23), (21, 22, 23), (12, 22, 23),
     (1, 22, 22), (24, 22, 23), (3, 22, 22), (2, 22, 22), (33, 22, 23), (6, 22, 23), (5, 22, 23),
     (30, 22, 23), (3, 22, 23)] = true := by rfl

set_option maxRecDepth 2400 in
private theorem rows531_valid : checkRows 531
    [(10, 22, 23), (9, 22, 23), (24, 22, 23), (7, 22, 23), (12, 22, 23), (15, 22, 23), (4, 23, 23),
     (39, 22, 24), (12, 22, 23), (7, 23, 23), (18, 22, 23), (9, 23, 23), (16, 22, 23), (3, 23, 23),
     (12, 23, 23), (5, 23, 23), (24, 22, 23), (15, 23, 23), (2, 23, 23), (9, 23, 23), (18, 23, 23),
     (5, 23, 23), (6, 23, 23), (3, 23, 23), (4, 23, 23), (15, 23, 23), (6, 23, 23), (1, 23, 23),
     (12, 23, 23), (3, 23, 23), (2, 23, 23), (15, 23, 24), (6, 23, 23), (5, 23, 23), (6, 23, 23),
     (3, 23, 23), (4, 23, 23), (9, 23, 24), (18, 23, 24), (1, 23, 23), (30, 23, 24), (15, 23, 24),
     (4, 23, 24), (3, 23, 24), (12, 23, 24), (13, 23, 24), (30, 23, 24), (9, 23, 24), (8, 23, 24),
     (9, 23, 24), (12, 23, 24), (5, 24, 24), (6, 24, 24), (15, 23, 24), (8, 24, 24), (15, 23, 24),
     (24, 23, 24), (1, 24, 24), (12, 24, 24), (3, 24, 24), (2, 24, 24), (15, 24, 24), (6, 24, 24),
     (5, 24, 24), (6, 24, 24), (3, 24, 24), (4, 24, 24), (9, 24, 24), (12, 24, 24), (1, 24, 24),
     (12, 24, 24), (9, 24, 24)] = true := by rfl

set_option maxRecDepth 2400 in
private theorem rows603_valid : checkRows 603
    [(4, 24, 24), (3, 24, 24), (6, 24, 24), (5, 24, 24), (6, 24, 24), (9, 24, 24), (2, 24, 24),
     (3, 24, 24), (18, 24, 25), (1, 24, 24), (6, 24, 24), (3, 24, 24), (2, 24, 24), (3, 24, 24),
     (24, 24, 25), (1, 24, 24), (12, 24, 25), (9, 24, 25), (8, 24, 25), (9, 24, 25), (6, 24, 25),
     (5, 24, 25), (6, 24, 25), (15, 24, 25), (14, 24, 25), (15, 24, 25), (12, 24, 25), (1, 25, 25),
     (12, 24, 25), (15, 24, 25), (14, 24, 25), (27, 24, 25), (6, 25, 25), (5, 25, 25), (6, 25, 25),
     (9, 25, 25), (8, 25, 25), (21, 24, 25), (12, 25, 25), (1, 25, 25), (24, 24, 25), (3, 25, 25),
     (2, 25, 25), (15, 25, 25), (6, 25, 25), (5, 25, 25), (18, 25, 25), (3, 25, 25), (8, 25, 25),
     (9, 25, 25), (6, 25, 25), (7, 25, 25), (12, 25, 25), (3, 25, 25), (4, 25, 25), (15, 25, 25),
     (18, 25, 26), (1, 25, 25), (30, 25, 26), (15, 25, 26), (4, 25, 25), (3, 25, 25), (12, 25, 26),
     (7, 25, 25), (6, 25, 25), (9, 25, 26), (8, 25, 26), (3, 25, 25), (12, 25, 26), (5, 25, 26),
     (30, 25, 26), (15, 25, 26)] = true := by rfl

set_option maxRecDepth 2400 in
private theorem rows675_valid : checkRows 675
    [(2, 25, 26), (15, 25, 26), (24, 25, 26), (5, 25, 26), (12, 25, 26), (3, 26, 26), (8, 25, 26),
     (9, 25, 26), (6, 26, 26), (7, 26, 26), (12, 25, 26), (3, 26, 26), (4, 26, 26), (15, 25, 26),
     (12, 26, 26), (1, 26, 26), (18, 25, 26), (9, 26, 26), (4, 26, 26), (3, 26, 26), (6, 26, 26),
     (5, 26, 26), (6, 26, 26), (15, 26, 26), (2, 26, 26), (3, 26, 26), (12, 26, 26), (1, 26, 26),
     (6, 26, 26), (15, 26, 26), (4, 26, 26), (3, 26, 26), (6, 26, 26), (5, 26, 26), (18, 26, 26),
     (9, 26, 26), (2, 26, 26), (15, 26, 26), (30, 26, 27), (5, 26, 26), (12, 26, 26), (3, 26, 26),
     (14, 26, 27), (9, 26, 26), (42, 26, 27), (7, 26, 26), (12, 26, 27), (9, 26, 27), (4, 26, 26),
     (15, 26, 27), (6, 26, 27), (7, 26, 27), (24, 26, 27), (15, 26, 27), (2, 26, 27), (3, 26, 27),
     (12, 26, 27), (1, 27, 27), (6, 26, 27), (33, 26, 27), (4, 27, 27), (3, 27, 27), (6, 27, 27),
     (5, 27, 27), (12, 26, 27), (21, 26, 27), (2, 27, 27), (9, 27, 27), (24, 26, 27), (13, 27, 27),
     (6, 27, 27), (15, 27, 27)] = true := by rfl

set_option maxRecDepth 2400 in
private theorem rows747_valid : checkRows 747
    [(4, 27, 27), (9, 27, 27), (18, 27, 27), (7, 27, 27), (18, 27, 27), (9, 27, 27), (14, 27, 27),
     (3, 27, 27), (12, 27, 27), (5, 27, 27), (30, 26, 28), (15, 27, 27), (2, 27, 27), (9, 27, 27),
     (18, 27, 27), (5, 27, 27), (6, 27, 27), (3, 27, 27), (4, 27, 27), (27, 27, 28), (6, 27, 27),
     (1, 27, 27), (18, 27, 28), (3, 27, 27), (2, 27, 27), (15, 27, 28), (6, 27, 27), (5, 27, 27),
     (18, 27, 28), (3, 27, 27), (10, 27, 28), (9, 27, 28), (18, 27, 28), (7, 27, 28), (12, 27, 28),
     (15, 27, 28), (4, 27, 28), (15, 27, 28), (12, 27, 28), (7, 27, 28), (30, 27, 28), (9, 27, 28),
     (10, 27, 28), (3, 28, 28), (18, 27, 28), (5, 28, 28), (6, 28, 28), (15, 27, 28), (2, 28, 28),
     (3, 28, 28), (24, 27, 28), (1, 28, 28), (12, 28, 28), (21, 27, 28), (8, 28, 28), (9, 28, 28),
     (6, 28, 28), (5, 28, 28), (6, 28, 28), (33, 27, 28), (10, 28, 28), (9, 28, 28), (12, 28, 28),
     (1, 28, 28), (12, 28, 28), (15, 28, 28), (4, 28, 28), (3, 28, 28), (6, 28, 28), (5, 28, 28),
     (6, 28, 28), (9, 28, 28)] = true := by rfl

set_option maxRecDepth 2400 in
private theorem rows819_valid : checkRows 819
    [(2, 28, 28), (3, 28, 28), (42, 27, 29), (1, 28, 28), (6, 28, 28), (3, 28, 28), (2, 28, 28),
     (3, 28, 28), (30, 28, 29), (1, 28, 28), (30, 28, 29), (9, 28, 28), (8, 28, 28), (21, 28, 29),
     (6, 28, 28), (5, 28, 28), (18, 28, 29), (15, 28, 29), (14, 28, 29), (15, 28, 29), (12, 28, 29),
     (11, 28, 29), (12, 28, 29), (15, 28, 29), (14, 28, 29), (15, 28, 29), (6, 28, 29), (7, 28, 29),
     (24, 28, 29), (9, 28, 29), (10, 28, 29), (21, 28, 29), (12, 28, 29), (1, 29, 29), (24, 28, 29),
     (3, 29, 29), (2, 29, 29), (3, 29, 29), (6, 29, 29), (1, 29, 29), (42, 28, 30), (3, 29, 29),
     (2, 29, 29), (9, 29, 29), (24, 28, 29), (7, 29, 29), (6, 29, 29), (15, 29, 29), (4, 29, 29),
     (9, 29, 29), (12, 29, 29), (7, 29, 29), (12, 29, 29), (9, 29, 29), (10, 29, 29), (3, 29, 29),
     (12, 29, 29), (5, 29, 29), (6, 29, 29), (15, 29, 29), (2, 29, 29), (3, 29, 29), (18, 29, 29),
     (1, 29, 29), (24, 29, 30), (3, 29, 29), (2, 29, 29), (15, 29, 30), (6, 29, 29), (5, 29, 29),
     (12, 29, 30), (3, 29, 29)] = true := by rfl

set_option maxRecDepth 2400 in
private theorem rows891_valid : checkRows 891
    [(8, 29, 29), (9, 29, 30), (6, 29, 29), (7, 29, 30), (12, 29, 30), (3, 29, 29), (4, 29, 30),
     (21, 29, 30), (12, 29, 30), (1, 29, 30), (18, 29, 30), (9, 29, 30), (4, 29, 30), (3, 30, 30),
     (6, 29, 30), (5, 30, 30), (30, 29, 30), (15, 29, 30), (2, 30, 30), (9, 30, 30), (12, 29, 30),
     (11, 30, 30), (6, 30, 30), (15, 29, 30), (4, 30, 30), (33, 29, 30), (6, 30, 30), (11, 30, 30),
     (18, 30, 30), (9, 30, 30), (2, 30, 30), (15, 30, 30), (24, 29, 30), (5, 30, 30), (18, 30, 30),
     (3, 30, 30), (16, 30, 30), (9, 30, 30), (18, 30, 30), (7, 30, 30), (12, 30, 30), (9, 30, 30),
     (4, 30, 30), (15, 30, 30), (6, 30, 30), (7, 30, 30), (30, 30, 31), (9, 30, 30), (2, 30, 30),
     (3, 30, 30), (12, 30, 30), (1, 30, 30), (6, 30, 30), (3, 30, 30), (2, 30, 30), (3, 30, 30),
     (6, 30, 30), (1, 30, 30), (42, 30, 31), (3, 30, 30), (2, 30, 30), (15, 30, 31), (24, 30, 31),
     (13, 30, 31), (12, 30, 31), (15, 30, 31), (10, 30, 31), (9, 30, 31), (12, 30, 31), (7, 30, 31),
     (42, 30, 31), (9, 30, 31)] = true := by rfl

set_option maxRecDepth 2400 in
private theorem rows963_valid : checkRows 963
    [(14, 30, 31), (27, 30, 31), (12, 30, 31), (17, 30, 31), (24, 30, 31), (15, 30, 31), (2, 31, 31),
     (21, 30, 31), (18, 30, 31), (5, 31, 31), (24, 30, 31), (3, 31, 31), (8, 31, 31), (27, 30, 31),
     (6, 31, 31), (11, 31, 31), (12, 31, 31), (3, 31, 31), (10, 31, 31), (15, 31, 31), (6, 31, 31),
     (7, 31, 31), (18, 31, 31), (3, 31, 31), (4, 31, 31), (21, 31, 31), (18, 31, 31), (1, 31, 31),
     (42, 30, 32), (15, 31, 31), (4, 31, 31), (3, 31, 31), (12, 31, 31), (7, 31, 31), (6, 31, 31),
     (9, 31, 31), (8, 31, 31), (3, 31, 31), (12, 31, 31), (5, 31, 31), (6, 31, 31), (15, 31, 31),
     (2, 31, 31), (3, 31, 31), (24, 31, 32), (1, 31, 31), (12, 31, 31), (3, 31, 31), (2, 31, 31),
     (9, 31, 31), (6, 31, 31), (5, 31, 31), (6, 31, 31), (3, 31, 31), (4, 31, 31), (9, 31, 32),
     (12, 31, 32), (1, 31, 31), (12, 31, 32), (9, 31, 32), (4, 31, 32), (3, 31, 32), (6, 31, 32),
     (5, 31, 32), (6, 31, 32), (9, 31, 32), (2, 32, 32), (3, 32, 32), (18, 31, 32), (1, 32, 32),
     (6, 32, 32), (3, 32, 32)] = true := by rfl

set_option maxRecDepth 2400 in
private theorem rows1035_valid : checkRows 1035
    [(2, 32, 32), (3, 32, 32), (24, 31, 32), (1, 32, 32), (12, 32, 32), (9, 32, 32), (8, 32, 32),
     (9, 32, 32), (6, 32, 32), (5, 32, 32), (6, 32, 32), (15, 32, 32), (14, 32, 32), (15, 32, 32),
     (12, 32, 32), (1, 32, 32), (12, 32, 32), (21, 32, 32), (16, 32, 32), (15, 32, 32), (6, 32, 32),
     (5, 32, 32), (6, 32, 32), (21, 32, 32), (10, 32, 32), (9, 32, 32), (12, 32, 32), (1, 32, 32),
     (24, 32, 32), (15, 32, 32), (4, 32, 32), (3, 32, 32), (6, 32, 32), (5, 32, 32), (18, 32, 32),
     (9, 32, 32), (2, 32, 32), (9, 32, 32), (24, 32, 33), (5, 32, 32), (6, 32, 32), (3, 32, 32),
     (4, 32, 32), (9, 32, 32), (18, 32, 33), (1, 32, 32), (12, 32, 33), (9, 32, 33), (4, 32, 32),
     (3, 32, 32), (6, 32, 33), (5, 32, 33), (6, 32, 33), (9, 32, 33), (2, 32, 33), (3, 32, 33),
     (12, 32, 33), (1, 33, 33), (24, 32, 33), (3, 33, 33), (2, 33, 33), (27, 32, 33), (6, 33, 33)] = true := by rfl

private theorem tierThreeRow {half : ℕ} (hlo : 171 ≤ half) (hhi : half ≤ 1097) :
    ∃ row, rowValid half row := by
  by_cases h0 : half < 243
  · exact row_of_checkRows (half := half) rows171_valid (by omega) (by change half < 243; omega)
  ·
    by_cases h1 : half < 315
    · exact row_of_checkRows (half := half) rows243_valid (by omega) (by change half < 315; omega)
    ·
      by_cases h2 : half < 387
      · exact row_of_checkRows (half := half) rows315_valid (by omega) (by change half < 387; omega)
      ·
        by_cases h3 : half < 459
        · exact row_of_checkRows (half := half) rows387_valid (by omega) (by change half < 459; omega)
        ·
          by_cases h4 : half < 531
          · exact row_of_checkRows (half := half) rows459_valid (by omega) (by change half < 531; omega)
          ·
            by_cases h5 : half < 603
            · exact row_of_checkRows (half := half) rows531_valid (by omega) (by change half < 603; omega)
            ·
              by_cases h6 : half < 675
              · exact row_of_checkRows (half := half) rows603_valid (by omega) (by change half < 675; omega)
              ·
                by_cases h7 : half < 747
                · exact row_of_checkRows (half := half) rows675_valid (by omega) (by change half < 747; omega)
                ·
                  by_cases h8 : half < 819
                  · exact row_of_checkRows (half := half) rows747_valid (by omega) (by change half < 819; omega)
                  ·
                    by_cases h9 : half < 891
                    · exact row_of_checkRows (half := half) rows819_valid (by omega) (by change half < 891; omega)
                    ·
                      by_cases h10 : half < 963
                      · exact row_of_checkRows (half := half) rows891_valid (by omega) (by change half < 963; omega)
                      ·
                        by_cases h11 : half < 1035
                        · exact row_of_checkRows (half := half) rows963_valid (by omega) (by change half < 1035; omega)
                        ·
                          exact row_of_checkRows (half := half) rows1035_valid (by omega) (by change half < 1098; omega)


private theorem primes_below_thirteen (p : ℕ) (hp : p.Prime) (hlt : p < 13) : p ∣ 2310 := by
  have hp2 := hp.two_le
  interval_cases p <;> norm_num at hp ⊢

/-- The first three tiers of V61, with their separate imbalance bounds. -/
theorem midpoint_P2_P2_le_2194 {n : ℕ} (he : Even n) (hlo : 16 ≤ n) (hhi : n ≤ 2194) :
    ∃ a b : ℕ, a ≤ b ∧ 1 < a ∧ 1 < b ∧ GoodPair n a b ∧ (a * b).Coprime 6 ∧
      AlmostPrime 2 a ∧ AlmostPrime 2 b ∧ bigOmega (a * b) ≤ 4 ∧
      b - a ≤ (if n ≤ 340 then if n ≤ 122 then 24 else 48 else 108) ∧
      ((b - a : ℕ) : ℝ) < (n : ℝ) ^ ((23 : ℝ) / 25) := by
  by_cases hsmall : n ≤ 340
  · simpa only [if_pos hsmall] using midpoint_P2_P2_le_340 he hlo hsmall
  obtain ⟨half, hhalf⟩ := he
  rw [show n = 2 * half by omega] at hsmall hhi ⊢
  have hloHalf : 171 ≤ half := by omega
  obtain ⟨row, hrow⟩ := tierThreeRow hloHalf (by omega)
  obtain ⟨d, hd, hc⟩ := certificate_of_row hloHalf hrow
  simpa only [if_neg hsmall] using
    (midpoint_of_certificate hc hd (q := 13) (by decide) (by omega) (by decide) primes_below_thirteen)

end Goldbach
