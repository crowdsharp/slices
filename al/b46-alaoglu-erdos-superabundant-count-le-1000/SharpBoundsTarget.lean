import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/al/b46-alaoglu-erdos-superabundant-count-le-1000/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Alaoglu–Erdős Superabundant Number Count #{1 ≤ n ≤ 1000 : ∀ m < n, σ(m)/m < σ(n)/n} ≥ C (Exact 15) (`|{1 <= n <= 1000 : forall 1 <= m < n, sigma(m) * n < sigma(n) * m}| >= C  (12 -> sharp 15)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 1000).filter (fun n => ∀ m ∈ Finset.Icc 1 (n - 1), ((Nat.divisors m).sum id) * n < ((Nat.divisors n).sum id) * m)).card : ℕ) : ℝ)

set_option maxRecDepth 6000

open Finset ArithmeticFunction

private def divisorTotal (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => divisorTotal n k + if n % (k+1)=0 then k+1 else 0

private theorem divisorTotal_sum (n k : ℕ) :
    divisorTotal n k = ∑ d ∈ Icc 1 k, if d ∣ n then d else 0 := by
  induction k with
  | zero => norm_num [divisorTotal]
  | succ k ih =>
    rw [divisorTotal, sum_Icc_succ_top (by omega), ih]
    simp only [Nat.dvd_iff_mod_eq_zero]

private theorem divisorTotal_filter (n : ℕ) :
    divisorTotal n n = ((Icc 1 n).filter (fun d => d ∣ n)).sum id := by
  rw [divisorTotal_sum, sum_filter]
  rfl

private theorem divisors_as_filter {n : ℕ} (hn : 0 < n) :
    n.divisors = (Icc 1 n).filter (fun d => d ∣ n) := by
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,(Nat.le_of_dvd hn h.1)⟩,h.1⟩,
    fun h => ⟨h.2,hn.ne'⟩⟩

private theorem divisorTotal_divisors {n : ℕ} (hn : 0 < n) :
    divisorTotal n n = n.divisors.sum id := by rw [divisors_as_filter hn, divisorTotal_filter]

private theorem proper_as_filter (n : ℕ) :
    n.properDivisors = (Icc 1 (n-1)).filter (fun d => d ∣ n) := by
  ext d
  simp only [Nat.mem_properDivisors, mem_filter, mem_Icc]
  constructor
  · intro h
    have hn : 0 < n := by omega
    exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,by omega⟩,h.1⟩
  · intro h
    have hn : n ≠ 0 := by omega
    exact ⟨h.2,by omega⟩

private theorem ratio_chain {a b c m n p : ℕ}
    (h1 : a*n < b*m) (h2 : b*p < c*n) (hm : 0 < m) (hp : 0 < p) : a*p < c*m := by
  apply Nat.lt_of_mul_lt_mul_right (a := n)
  calc
    a*p*n = (a*n)*p := by ac_rfl
    _ < (b*m)*p := Nat.mul_lt_mul_of_pos_right h1 hp
    _ = (b*p)*m := by ac_rfl
    _ < (c*n)*m := Nat.mul_lt_mul_of_pos_right h2 hm
    _ = c*m*n := by ac_rfl

private theorem record_1 (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m < 1) :
    divisorTotal m m * 1 < 1 * m := by omega

private theorem gap_2_1 : ∀ r : Fin 1, divisorTotal (1 + r.val) (1 + r.val) * 2 < 3 * (1 + r.val) := by
  decide +kernel

private theorem gap_2 (j : ℕ) (hj0 : 1 ≤ j) (hj1 : j < 2) :
    divisorTotal j j * 2 < 3 * j := by
  have h := gap_2_1 ⟨j-1, by omega⟩
  have he : 1 + (j-1) = j := by omega
  simpa only [he] using h

private theorem record_2 (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m < 2) :
    divisorTotal m m * 2 < 3 * m := by
  by_cases h : m < 1
  · exact ratio_chain (record_1 m hm0 h)
      (by decide : 1 * 2 < 3 * 1) hm0 (by decide)
  · exact gap_2 m (by omega) hm1

private theorem gap_4_2 : ∀ r : Fin 2, divisorTotal (2 + r.val) (2 + r.val) * 4 < 7 * (2 + r.val) := by
  decide +kernel

private theorem gap_4 (j : ℕ) (hj0 : 2 ≤ j) (hj1 : j < 4) :
    divisorTotal j j * 4 < 7 * j := by
  have h := gap_4_2 ⟨j-2, by omega⟩
  have he : 2 + (j-2) = j := by omega
  simpa only [he] using h

private theorem record_4 (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m < 4) :
    divisorTotal m m * 4 < 7 * m := by
  by_cases h : m < 2
  · exact ratio_chain (record_2 m hm0 h)
      (by decide : 3 * 4 < 7 * 2) hm0 (by decide)
  · exact gap_4 m (by omega) hm1

private theorem gap_6_4 : ∀ r : Fin 2, divisorTotal (4 + r.val) (4 + r.val) * 6 < 12 * (4 + r.val) := by
  decide +kernel

private theorem gap_6 (j : ℕ) (hj0 : 4 ≤ j) (hj1 : j < 6) :
    divisorTotal j j * 6 < 12 * j := by
  have h := gap_6_4 ⟨j-4, by omega⟩
  have he : 4 + (j-4) = j := by omega
  simpa only [he] using h

private theorem record_6 (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m < 6) :
    divisorTotal m m * 6 < 12 * m := by
  by_cases h : m < 4
  · exact ratio_chain (record_4 m hm0 h)
      (by decide : 7 * 6 < 12 * 4) hm0 (by decide)
  · exact gap_6 m (by omega) hm1

private theorem gap_12_6 : ∀ r : Fin 6, divisorTotal (6 + r.val) (6 + r.val) * 12 < 28 * (6 + r.val) := by
  decide +kernel

private theorem gap_12 (j : ℕ) (hj0 : 6 ≤ j) (hj1 : j < 12) :
    divisorTotal j j * 12 < 28 * j := by
  have h := gap_12_6 ⟨j-6, by omega⟩
  have he : 6 + (j-6) = j := by omega
  simpa only [he] using h

private theorem record_12 (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m < 12) :
    divisorTotal m m * 12 < 28 * m := by
  by_cases h : m < 6
  · exact ratio_chain (record_6 m hm0 h)
      (by decide : 12 * 12 < 28 * 6) hm0 (by decide)
  · exact gap_12 m (by omega) hm1

private theorem gap_24_12 : ∀ r : Fin 12, divisorTotal (12 + r.val) (12 + r.val) * 24 < 60 * (12 + r.val) := by
  decide +kernel

private theorem gap_24 (j : ℕ) (hj0 : 12 ≤ j) (hj1 : j < 24) :
    divisorTotal j j * 24 < 60 * j := by
  have h := gap_24_12 ⟨j-12, by omega⟩
  have he : 12 + (j-12) = j := by omega
  simpa only [he] using h

private theorem record_24 (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m < 24) :
    divisorTotal m m * 24 < 60 * m := by
  by_cases h : m < 12
  · exact ratio_chain (record_12 m hm0 h)
      (by decide : 28 * 24 < 60 * 12) hm0 (by decide)
  · exact gap_24 m (by omega) hm1

private theorem gap_36_24 : ∀ r : Fin 12, divisorTotal (24 + r.val) (24 + r.val) * 36 < 91 * (24 + r.val) := by
  decide +kernel

private theorem gap_36 (j : ℕ) (hj0 : 24 ≤ j) (hj1 : j < 36) :
    divisorTotal j j * 36 < 91 * j := by
  have h := gap_36_24 ⟨j-24, by omega⟩
  have he : 24 + (j-24) = j := by omega
  simpa only [he] using h

private theorem record_36 (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m < 36) :
    divisorTotal m m * 36 < 91 * m := by
  by_cases h : m < 24
  · exact ratio_chain (record_24 m hm0 h)
      (by decide : 60 * 36 < 91 * 24) hm0 (by decide)
  · exact gap_36 m (by omega) hm1

private theorem gap_48_36 : ∀ r : Fin 12, divisorTotal (36 + r.val) (36 + r.val) * 48 < 124 * (36 + r.val) := by
  decide +kernel

private theorem gap_48 (j : ℕ) (hj0 : 36 ≤ j) (hj1 : j < 48) :
    divisorTotal j j * 48 < 124 * j := by
  have h := gap_48_36 ⟨j-36, by omega⟩
  have he : 36 + (j-36) = j := by omega
  simpa only [he] using h

private theorem record_48 (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m < 48) :
    divisorTotal m m * 48 < 124 * m := by
  by_cases h : m < 36
  · exact ratio_chain (record_36 m hm0 h)
      (by decide : 91 * 48 < 124 * 36) hm0 (by decide)
  · exact gap_48 m (by omega) hm1

private theorem gap_60_48 : ∀ r : Fin 12, divisorTotal (48 + r.val) (48 + r.val) * 60 < 168 * (48 + r.val) := by
  decide +kernel

private theorem gap_60 (j : ℕ) (hj0 : 48 ≤ j) (hj1 : j < 60) :
    divisorTotal j j * 60 < 168 * j := by
  have h := gap_60_48 ⟨j-48, by omega⟩
  have he : 48 + (j-48) = j := by omega
  simpa only [he] using h

private theorem record_60 (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m < 60) :
    divisorTotal m m * 60 < 168 * m := by
  by_cases h : m < 48
  · exact ratio_chain (record_48 m hm0 h)
      (by decide : 124 * 60 < 168 * 48) hm0 (by decide)
  · exact gap_60 m (by omega) hm1

private theorem gap_120_60 : ∀ r : Fin 16, divisorTotal (60 + r.val) (60 + r.val) * 120 < 360 * (60 + r.val) := by
  decide +kernel

private theorem gap_120_76 : ∀ r : Fin 16, divisorTotal (76 + r.val) (76 + r.val) * 120 < 360 * (76 + r.val) := by
  decide +kernel

private theorem gap_120_92 : ∀ r : Fin 16, divisorTotal (92 + r.val) (92 + r.val) * 120 < 360 * (92 + r.val) := by
  decide +kernel

private theorem gap_120_108 : ∀ r : Fin 12, divisorTotal (108 + r.val) (108 + r.val) * 120 < 360 * (108 + r.val) := by
  decide +kernel

private theorem gap_120 (j : ℕ) (hj0 : 60 ≤ j) (hj1 : j < 120) :
    divisorTotal j j * 120 < 360 * j := by
  by_cases h76 : j < 76
  · have h := gap_120_60 ⟨j-60, by omega⟩
    have he : 60 + (j-60) = j := by omega
    simpa only [he] using h
  by_cases h92 : j < 92
  · have h := gap_120_76 ⟨j-76, by omega⟩
    have he : 76 + (j-76) = j := by omega
    simpa only [he] using h
  by_cases h108 : j < 108
  · have h := gap_120_92 ⟨j-92, by omega⟩
    have he : 92 + (j-92) = j := by omega
    simpa only [he] using h
  have h := gap_120_108 ⟨j-108, by omega⟩
  have he : 108 + (j-108) = j := by omega
  simpa only [he] using h

private theorem record_120 (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m < 120) :
    divisorTotal m m * 120 < 360 * m := by
  by_cases h : m < 60
  · exact ratio_chain (record_60 m hm0 h)
      (by decide : 168 * 120 < 360 * 60) hm0 (by decide)
  · exact gap_120 m (by omega) hm1

private theorem gap_180_120 : ∀ r : Fin 16, divisorTotal (120 + r.val) (120 + r.val) * 180 < 546 * (120 + r.val) := by
  decide +kernel

private theorem gap_180_136 : ∀ r : Fin 16, divisorTotal (136 + r.val) (136 + r.val) * 180 < 546 * (136 + r.val) := by
  decide +kernel

private theorem gap_180_152 : ∀ r : Fin 16, divisorTotal (152 + r.val) (152 + r.val) * 180 < 546 * (152 + r.val) := by
  decide +kernel

private theorem gap_180_168 : ∀ r : Fin 12, divisorTotal (168 + r.val) (168 + r.val) * 180 < 546 * (168 + r.val) := by
  decide +kernel

private theorem gap_180 (j : ℕ) (hj0 : 120 ≤ j) (hj1 : j < 180) :
    divisorTotal j j * 180 < 546 * j := by
  by_cases h136 : j < 136
  · have h := gap_180_120 ⟨j-120, by omega⟩
    have he : 120 + (j-120) = j := by omega
    simpa only [he] using h
  by_cases h152 : j < 152
  · have h := gap_180_136 ⟨j-136, by omega⟩
    have he : 136 + (j-136) = j := by omega
    simpa only [he] using h
  by_cases h168 : j < 168
  · have h := gap_180_152 ⟨j-152, by omega⟩
    have he : 152 + (j-152) = j := by omega
    simpa only [he] using h
  have h := gap_180_168 ⟨j-168, by omega⟩
  have he : 168 + (j-168) = j := by omega
  simpa only [he] using h

private theorem record_180 (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m < 180) :
    divisorTotal m m * 180 < 546 * m := by
  by_cases h : m < 120
  · exact ratio_chain (record_120 m hm0 h)
      (by decide : 360 * 180 < 546 * 120) hm0 (by decide)
  · exact gap_180 m (by omega) hm1

private theorem gap_240_180 : ∀ r : Fin 16, divisorTotal (180 + r.val) (180 + r.val) * 240 < 744 * (180 + r.val) := by
  decide +kernel

private theorem gap_240_196 : ∀ r : Fin 16, divisorTotal (196 + r.val) (196 + r.val) * 240 < 744 * (196 + r.val) := by
  decide +kernel

private theorem gap_240_212 : ∀ r : Fin 16, divisorTotal (212 + r.val) (212 + r.val) * 240 < 744 * (212 + r.val) := by
  decide +kernel

private theorem gap_240_228 : ∀ r : Fin 12, divisorTotal (228 + r.val) (228 + r.val) * 240 < 744 * (228 + r.val) := by
  decide +kernel

private theorem gap_240 (j : ℕ) (hj0 : 180 ≤ j) (hj1 : j < 240) :
    divisorTotal j j * 240 < 744 * j := by
  by_cases h196 : j < 196
  · have h := gap_240_180 ⟨j-180, by omega⟩
    have he : 180 + (j-180) = j := by omega
    simpa only [he] using h
  by_cases h212 : j < 212
  · have h := gap_240_196 ⟨j-196, by omega⟩
    have he : 196 + (j-196) = j := by omega
    simpa only [he] using h
  by_cases h228 : j < 228
  · have h := gap_240_212 ⟨j-212, by omega⟩
    have he : 212 + (j-212) = j := by omega
    simpa only [he] using h
  have h := gap_240_228 ⟨j-228, by omega⟩
  have he : 228 + (j-228) = j := by omega
  simpa only [he] using h

private theorem record_240 (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m < 240) :
    divisorTotal m m * 240 < 744 * m := by
  by_cases h : m < 180
  · exact ratio_chain (record_180 m hm0 h)
      (by decide : 546 * 240 < 744 * 180) hm0 (by decide)
  · exact gap_240 m (by omega) hm1

private theorem gap_360_240 : ∀ r : Fin 16, divisorTotal (240 + r.val) (240 + r.val) * 360 < 1170 * (240 + r.val) := by
  decide +kernel

private theorem gap_360_256 : ∀ r : Fin 16, divisorTotal (256 + r.val) (256 + r.val) * 360 < 1170 * (256 + r.val) := by
  decide +kernel

private theorem gap_360_272 : ∀ r : Fin 16, divisorTotal (272 + r.val) (272 + r.val) * 360 < 1170 * (272 + r.val) := by
  decide +kernel

private theorem gap_360_288 : ∀ r : Fin 16, divisorTotal (288 + r.val) (288 + r.val) * 360 < 1170 * (288 + r.val) := by
  decide +kernel

private theorem gap_360_304 : ∀ r : Fin 16, divisorTotal (304 + r.val) (304 + r.val) * 360 < 1170 * (304 + r.val) := by
  decide +kernel

private theorem gap_360_320 : ∀ r : Fin 16, divisorTotal (320 + r.val) (320 + r.val) * 360 < 1170 * (320 + r.val) := by
  decide +kernel

private theorem gap_360_336 : ∀ r : Fin 16, divisorTotal (336 + r.val) (336 + r.val) * 360 < 1170 * (336 + r.val) := by
  decide +kernel

private theorem gap_360_352 : ∀ r : Fin 8, divisorTotal (352 + r.val) (352 + r.val) * 360 < 1170 * (352 + r.val) := by
  decide +kernel

private theorem gap_360 (j : ℕ) (hj0 : 240 ≤ j) (hj1 : j < 360) :
    divisorTotal j j * 360 < 1170 * j := by
  by_cases h256 : j < 256
  · have h := gap_360_240 ⟨j-240, by omega⟩
    have he : 240 + (j-240) = j := by omega
    simpa only [he] using h
  by_cases h272 : j < 272
  · have h := gap_360_256 ⟨j-256, by omega⟩
    have he : 256 + (j-256) = j := by omega
    simpa only [he] using h
  by_cases h288 : j < 288
  · have h := gap_360_272 ⟨j-272, by omega⟩
    have he : 272 + (j-272) = j := by omega
    simpa only [he] using h
  by_cases h304 : j < 304
  · have h := gap_360_288 ⟨j-288, by omega⟩
    have he : 288 + (j-288) = j := by omega
    simpa only [he] using h
  by_cases h320 : j < 320
  · have h := gap_360_304 ⟨j-304, by omega⟩
    have he : 304 + (j-304) = j := by omega
    simpa only [he] using h
  by_cases h336 : j < 336
  · have h := gap_360_320 ⟨j-320, by omega⟩
    have he : 320 + (j-320) = j := by omega
    simpa only [he] using h
  by_cases h352 : j < 352
  · have h := gap_360_336 ⟨j-336, by omega⟩
    have he : 336 + (j-336) = j := by omega
    simpa only [he] using h
  have h := gap_360_352 ⟨j-352, by omega⟩
  have he : 352 + (j-352) = j := by omega
  simpa only [he] using h

private theorem record_360 (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m < 360) :
    divisorTotal m m * 360 < 1170 * m := by
  by_cases h : m < 240
  · exact ratio_chain (record_240 m hm0 h)
      (by decide : 744 * 360 < 1170 * 240) hm0 (by decide)
  · exact gap_360 m (by omega) hm1

private theorem gap_720_360 : ∀ r : Fin 16, divisorTotal (360 + r.val) (360 + r.val) * 720 < 2418 * (360 + r.val) := by
  decide +kernel

private theorem gap_720_376 : ∀ r : Fin 16, divisorTotal (376 + r.val) (376 + r.val) * 720 < 2418 * (376 + r.val) := by
  decide +kernel

private theorem gap_720_392 : ∀ r : Fin 16, divisorTotal (392 + r.val) (392 + r.val) * 720 < 2418 * (392 + r.val) := by
  decide +kernel

private theorem gap_720_408 : ∀ r : Fin 16, divisorTotal (408 + r.val) (408 + r.val) * 720 < 2418 * (408 + r.val) := by
  decide +kernel

private theorem gap_720_424 : ∀ r : Fin 16, divisorTotal (424 + r.val) (424 + r.val) * 720 < 2418 * (424 + r.val) := by
  decide +kernel

private theorem gap_720_440 : ∀ r : Fin 16, divisorTotal (440 + r.val) (440 + r.val) * 720 < 2418 * (440 + r.val) := by
  decide +kernel

private theorem gap_720_456 : ∀ r : Fin 16, divisorTotal (456 + r.val) (456 + r.val) * 720 < 2418 * (456 + r.val) := by
  decide +kernel

private theorem gap_720_472 : ∀ r : Fin 16, divisorTotal (472 + r.val) (472 + r.val) * 720 < 2418 * (472 + r.val) := by
  decide +kernel

private theorem gap_720_488 : ∀ r : Fin 16, divisorTotal (488 + r.val) (488 + r.val) * 720 < 2418 * (488 + r.val) := by
  decide +kernel

private theorem gap_720_504 : ∀ r : Fin 16, divisorTotal (504 + r.val) (504 + r.val) * 720 < 2418 * (504 + r.val) := by
  decide +kernel

private theorem gap_720_520 : ∀ r : Fin 16, divisorTotal (520 + r.val) (520 + r.val) * 720 < 2418 * (520 + r.val) := by
  decide +kernel

private theorem gap_720_536 : ∀ r : Fin 16, divisorTotal (536 + r.val) (536 + r.val) * 720 < 2418 * (536 + r.val) := by
  decide +kernel

private theorem gap_720_552 : ∀ r : Fin 16, divisorTotal (552 + r.val) (552 + r.val) * 720 < 2418 * (552 + r.val) := by
  decide +kernel

private theorem gap_720_568 : ∀ r : Fin 16, divisorTotal (568 + r.val) (568 + r.val) * 720 < 2418 * (568 + r.val) := by
  decide +kernel

private theorem gap_720_584 : ∀ r : Fin 16, divisorTotal (584 + r.val) (584 + r.val) * 720 < 2418 * (584 + r.val) := by
  decide +kernel

private theorem gap_720_600 : ∀ r : Fin 16, divisorTotal (600 + r.val) (600 + r.val) * 720 < 2418 * (600 + r.val) := by
  decide +kernel

private theorem gap_720_616 : ∀ r : Fin 16, divisorTotal (616 + r.val) (616 + r.val) * 720 < 2418 * (616 + r.val) := by
  decide +kernel

private theorem gap_720_632 : ∀ r : Fin 16, divisorTotal (632 + r.val) (632 + r.val) * 720 < 2418 * (632 + r.val) := by
  decide +kernel

private theorem gap_720_648 : ∀ r : Fin 16, divisorTotal (648 + r.val) (648 + r.val) * 720 < 2418 * (648 + r.val) := by
  decide +kernel

private theorem gap_720_664 : ∀ r : Fin 16, divisorTotal (664 + r.val) (664 + r.val) * 720 < 2418 * (664 + r.val) := by
  decide +kernel

private theorem gap_720_680 : ∀ r : Fin 16, divisorTotal (680 + r.val) (680 + r.val) * 720 < 2418 * (680 + r.val) := by
  decide +kernel

private theorem gap_720_696 : ∀ r : Fin 16, divisorTotal (696 + r.val) (696 + r.val) * 720 < 2418 * (696 + r.val) := by
  decide +kernel

private theorem gap_720_712 : ∀ r : Fin 8, divisorTotal (712 + r.val) (712 + r.val) * 720 < 2418 * (712 + r.val) := by
  decide +kernel

private theorem gap_720 (j : ℕ) (hj0 : 360 ≤ j) (hj1 : j < 720) :
    divisorTotal j j * 720 < 2418 * j := by
  by_cases h376 : j < 376
  · have h := gap_720_360 ⟨j-360, by omega⟩
    have he : 360 + (j-360) = j := by omega
    simpa only [he] using h
  by_cases h392 : j < 392
  · have h := gap_720_376 ⟨j-376, by omega⟩
    have he : 376 + (j-376) = j := by omega
    simpa only [he] using h
  by_cases h408 : j < 408
  · have h := gap_720_392 ⟨j-392, by omega⟩
    have he : 392 + (j-392) = j := by omega
    simpa only [he] using h
  by_cases h424 : j < 424
  · have h := gap_720_408 ⟨j-408, by omega⟩
    have he : 408 + (j-408) = j := by omega
    simpa only [he] using h
  by_cases h440 : j < 440
  · have h := gap_720_424 ⟨j-424, by omega⟩
    have he : 424 + (j-424) = j := by omega
    simpa only [he] using h
  by_cases h456 : j < 456
  · have h := gap_720_440 ⟨j-440, by omega⟩
    have he : 440 + (j-440) = j := by omega
    simpa only [he] using h
  by_cases h472 : j < 472
  · have h := gap_720_456 ⟨j-456, by omega⟩
    have he : 456 + (j-456) = j := by omega
    simpa only [he] using h
  by_cases h488 : j < 488
  · have h := gap_720_472 ⟨j-472, by omega⟩
    have he : 472 + (j-472) = j := by omega
    simpa only [he] using h
  by_cases h504 : j < 504
  · have h := gap_720_488 ⟨j-488, by omega⟩
    have he : 488 + (j-488) = j := by omega
    simpa only [he] using h
  by_cases h520 : j < 520
  · have h := gap_720_504 ⟨j-504, by omega⟩
    have he : 504 + (j-504) = j := by omega
    simpa only [he] using h
  by_cases h536 : j < 536
  · have h := gap_720_520 ⟨j-520, by omega⟩
    have he : 520 + (j-520) = j := by omega
    simpa only [he] using h
  by_cases h552 : j < 552
  · have h := gap_720_536 ⟨j-536, by omega⟩
    have he : 536 + (j-536) = j := by omega
    simpa only [he] using h
  by_cases h568 : j < 568
  · have h := gap_720_552 ⟨j-552, by omega⟩
    have he : 552 + (j-552) = j := by omega
    simpa only [he] using h
  by_cases h584 : j < 584
  · have h := gap_720_568 ⟨j-568, by omega⟩
    have he : 568 + (j-568) = j := by omega
    simpa only [he] using h
  by_cases h600 : j < 600
  · have h := gap_720_584 ⟨j-584, by omega⟩
    have he : 584 + (j-584) = j := by omega
    simpa only [he] using h
  by_cases h616 : j < 616
  · have h := gap_720_600 ⟨j-600, by omega⟩
    have he : 600 + (j-600) = j := by omega
    simpa only [he] using h
  by_cases h632 : j < 632
  · have h := gap_720_616 ⟨j-616, by omega⟩
    have he : 616 + (j-616) = j := by omega
    simpa only [he] using h
  by_cases h648 : j < 648
  · have h := gap_720_632 ⟨j-632, by omega⟩
    have he : 632 + (j-632) = j := by omega
    simpa only [he] using h
  by_cases h664 : j < 664
  · have h := gap_720_648 ⟨j-648, by omega⟩
    have he : 648 + (j-648) = j := by omega
    simpa only [he] using h
  by_cases h680 : j < 680
  · have h := gap_720_664 ⟨j-664, by omega⟩
    have he : 664 + (j-664) = j := by omega
    simpa only [he] using h
  by_cases h696 : j < 696
  · have h := gap_720_680 ⟨j-680, by omega⟩
    have he : 680 + (j-680) = j := by omega
    simpa only [he] using h
  by_cases h712 : j < 712
  · have h := gap_720_696 ⟨j-696, by omega⟩
    have he : 696 + (j-696) = j := by omega
    simpa only [he] using h
  have h := gap_720_712 ⟨j-712, by omega⟩
  have he : 712 + (j-712) = j := by omega
  simpa only [he] using h

private theorem record_720 (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m < 720) :
    divisorTotal m m * 720 < 2418 * m := by
  by_cases h : m < 360
  · exact ratio_chain (record_360 m hm0 h)
      (by decide : 1170 * 720 < 2418 * 360) hm0 (by decide)
  · exact gap_720 m (by omega) hm1

private theorem gap_840_720 : ∀ r : Fin 16, divisorTotal (720 + r.val) (720 + r.val) * 840 < 2880 * (720 + r.val) := by
  decide +kernel

private theorem gap_840_736 : ∀ r : Fin 16, divisorTotal (736 + r.val) (736 + r.val) * 840 < 2880 * (736 + r.val) := by
  decide +kernel

private theorem gap_840_752 : ∀ r : Fin 16, divisorTotal (752 + r.val) (752 + r.val) * 840 < 2880 * (752 + r.val) := by
  decide +kernel

private theorem gap_840_768 : ∀ r : Fin 16, divisorTotal (768 + r.val) (768 + r.val) * 840 < 2880 * (768 + r.val) := by
  decide +kernel

private theorem gap_840_784 : ∀ r : Fin 16, divisorTotal (784 + r.val) (784 + r.val) * 840 < 2880 * (784 + r.val) := by
  decide +kernel

private theorem gap_840_800 : ∀ r : Fin 16, divisorTotal (800 + r.val) (800 + r.val) * 840 < 2880 * (800 + r.val) := by
  decide +kernel

private theorem gap_840_816 : ∀ r : Fin 16, divisorTotal (816 + r.val) (816 + r.val) * 840 < 2880 * (816 + r.val) := by
  decide +kernel

private theorem gap_840_832 : ∀ r : Fin 8, divisorTotal (832 + r.val) (832 + r.val) * 840 < 2880 * (832 + r.val) := by
  decide +kernel

private theorem gap_840 (j : ℕ) (hj0 : 720 ≤ j) (hj1 : j < 840) :
    divisorTotal j j * 840 < 2880 * j := by
  by_cases h736 : j < 736
  · have h := gap_840_720 ⟨j-720, by omega⟩
    have he : 720 + (j-720) = j := by omega
    simpa only [he] using h
  by_cases h752 : j < 752
  · have h := gap_840_736 ⟨j-736, by omega⟩
    have he : 736 + (j-736) = j := by omega
    simpa only [he] using h
  by_cases h768 : j < 768
  · have h := gap_840_752 ⟨j-752, by omega⟩
    have he : 752 + (j-752) = j := by omega
    simpa only [he] using h
  by_cases h784 : j < 784
  · have h := gap_840_768 ⟨j-768, by omega⟩
    have he : 768 + (j-768) = j := by omega
    simpa only [he] using h
  by_cases h800 : j < 800
  · have h := gap_840_784 ⟨j-784, by omega⟩
    have he : 784 + (j-784) = j := by omega
    simpa only [he] using h
  by_cases h816 : j < 816
  · have h := gap_840_800 ⟨j-800, by omega⟩
    have he : 800 + (j-800) = j := by omega
    simpa only [he] using h
  by_cases h832 : j < 832
  · have h := gap_840_816 ⟨j-816, by omega⟩
    have he : 816 + (j-816) = j := by omega
    simpa only [he] using h
  have h := gap_840_832 ⟨j-832, by omega⟩
  have he : 832 + (j-832) = j := by omega
  simpa only [he] using h

private theorem record_840 (m : ℕ) (hm0 : 1 ≤ m) (hm1 : m < 840) :
    divisorTotal m m * 840 < 2880 * m := by
  by_cases h : m < 720
  · exact ratio_chain (record_720 m hm0 h)
      (by decide : 2418 * 840 < 2880 * 720) hm0 (by decide)
  · exact gap_840 m (by omega) hm1

theorem target_bound : target_pred (15) := by
  unfold target_pred
  change (↑(15:ℕ):ℝ) ≤ _
  apply Nat.cast_le.mpr
  rw [show (15:ℕ) = ({1,2,4,6,12,24,36,48,60,120,180,240,360,720,840}:Finset ℕ).card by decide +kernel]
  apply card_le_card
  intro n hn
  simp only [mem_insert,mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _]
    refine ⟨by norm_num [mem_Icc], ?_⟩
    intro m hm
    have hm0 := (mem_Icc.mp hm).1
    have hm1 : m < 1 := by have h := (mem_Icc.mp hm).2; omega
    rw [← divisorTotal_divisors hm0, ← divisorTotal_divisors (by decide : 0 < 1),
      show divisorTotal 1 1 = 1 from rfl]
    exact record_1 m hm0 hm1
  · rw [@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _]
    refine ⟨by norm_num [mem_Icc], ?_⟩
    intro m hm
    have hm0 := (mem_Icc.mp hm).1
    have hm1 : m < 2 := by have h := (mem_Icc.mp hm).2; omega
    rw [← divisorTotal_divisors hm0, ← divisorTotal_divisors (by decide : 0 < 2),
      show divisorTotal 2 2 = 3 from rfl]
    exact record_2 m hm0 hm1
  · rw [@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _]
    refine ⟨by norm_num [mem_Icc], ?_⟩
    intro m hm
    have hm0 := (mem_Icc.mp hm).1
    have hm1 : m < 4 := by have h := (mem_Icc.mp hm).2; omega
    rw [← divisorTotal_divisors hm0, ← divisorTotal_divisors (by decide : 0 < 4),
      show divisorTotal 4 4 = 7 from rfl]
    exact record_4 m hm0 hm1
  · rw [@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _]
    refine ⟨by norm_num [mem_Icc], ?_⟩
    intro m hm
    have hm0 := (mem_Icc.mp hm).1
    have hm1 : m < 6 := by have h := (mem_Icc.mp hm).2; omega
    rw [← divisorTotal_divisors hm0, ← divisorTotal_divisors (by decide : 0 < 6),
      show divisorTotal 6 6 = 12 from rfl]
    exact record_6 m hm0 hm1
  · rw [@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _]
    refine ⟨by norm_num [mem_Icc], ?_⟩
    intro m hm
    have hm0 := (mem_Icc.mp hm).1
    have hm1 : m < 12 := by have h := (mem_Icc.mp hm).2; omega
    rw [← divisorTotal_divisors hm0, ← divisorTotal_divisors (by decide : 0 < 12),
      show divisorTotal 12 12 = 28 from rfl]
    exact record_12 m hm0 hm1
  · rw [@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _]
    refine ⟨by norm_num [mem_Icc], ?_⟩
    intro m hm
    have hm0 := (mem_Icc.mp hm).1
    have hm1 : m < 24 := by have h := (mem_Icc.mp hm).2; omega
    rw [← divisorTotal_divisors hm0, ← divisorTotal_divisors (by decide : 0 < 24),
      show divisorTotal 24 24 = 60 from rfl]
    exact record_24 m hm0 hm1
  · rw [@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _]
    refine ⟨by norm_num [mem_Icc], ?_⟩
    intro m hm
    have hm0 := (mem_Icc.mp hm).1
    have hm1 : m < 36 := by have h := (mem_Icc.mp hm).2; omega
    rw [← divisorTotal_divisors hm0, ← divisorTotal_divisors (by decide : 0 < 36),
      show divisorTotal 36 36 = 91 from rfl]
    exact record_36 m hm0 hm1
  · rw [@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _]
    refine ⟨by norm_num [mem_Icc], ?_⟩
    intro m hm
    have hm0 := (mem_Icc.mp hm).1
    have hm1 : m < 48 := by have h := (mem_Icc.mp hm).2; omega
    rw [← divisorTotal_divisors hm0, ← divisorTotal_divisors (by decide : 0 < 48),
      show divisorTotal 48 48 = 124 from rfl]
    exact record_48 m hm0 hm1
  · rw [@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _]
    refine ⟨by norm_num [mem_Icc], ?_⟩
    intro m hm
    have hm0 := (mem_Icc.mp hm).1
    have hm1 : m < 60 := by have h := (mem_Icc.mp hm).2; omega
    rw [← divisorTotal_divisors hm0, ← divisorTotal_divisors (by decide : 0 < 60),
      show divisorTotal 60 60 = 168 from rfl]
    exact record_60 m hm0 hm1
  · rw [@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _]
    refine ⟨by norm_num [mem_Icc], ?_⟩
    intro m hm
    have hm0 := (mem_Icc.mp hm).1
    have hm1 : m < 120 := by have h := (mem_Icc.mp hm).2; omega
    rw [← divisorTotal_divisors hm0, ← divisorTotal_divisors (by decide : 0 < 120),
      show divisorTotal 120 120 = 360 from rfl]
    exact record_120 m hm0 hm1
  · rw [@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _]
    refine ⟨by norm_num [mem_Icc], ?_⟩
    intro m hm
    have hm0 := (mem_Icc.mp hm).1
    have hm1 : m < 180 := by have h := (mem_Icc.mp hm).2; omega
    rw [← divisorTotal_divisors hm0, ← divisorTotal_divisors (by decide : 0 < 180),
      show divisorTotal 180 180 = 546 from rfl]
    exact record_180 m hm0 hm1
  · rw [@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _]
    refine ⟨by norm_num [mem_Icc], ?_⟩
    intro m hm
    have hm0 := (mem_Icc.mp hm).1
    have hm1 : m < 240 := by have h := (mem_Icc.mp hm).2; omega
    rw [← divisorTotal_divisors hm0, ← divisorTotal_divisors (by decide : 0 < 240),
      show divisorTotal 240 240 = 744 from rfl]
    exact record_240 m hm0 hm1
  · rw [@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _]
    refine ⟨by norm_num [mem_Icc], ?_⟩
    intro m hm
    have hm0 := (mem_Icc.mp hm).1
    have hm1 : m < 360 := by have h := (mem_Icc.mp hm).2; omega
    rw [← divisorTotal_divisors hm0, ← divisorTotal_divisors (by decide : 0 < 360),
      show divisorTotal 360 360 = 1170 from rfl]
    exact record_360 m hm0 hm1
  · rw [@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _]
    refine ⟨by norm_num [mem_Icc], ?_⟩
    intro m hm
    have hm0 := (mem_Icc.mp hm).1
    have hm1 : m < 720 := by have h := (mem_Icc.mp hm).2; omega
    rw [← divisorTotal_divisors hm0, ← divisorTotal_divisors (by decide : 0 < 720),
      show divisorTotal 720 720 = 2418 from rfl]
    exact record_720 m hm0 hm1
  · rw [@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _]
    refine ⟨by norm_num [mem_Icc], ?_⟩
    intro m hm
    have hm0 := (mem_Icc.mp hm).1
    have hm1 : m < 840 := by have h := (mem_Icc.mp hm).2; omega
    rw [← divisorTotal_divisors hm0, ← divisorTotal_divisors (by decide : 0 < 840),
      show divisorTotal 840 840 = 2880 from rfl]
    exact record_840 m hm0 hm1

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
