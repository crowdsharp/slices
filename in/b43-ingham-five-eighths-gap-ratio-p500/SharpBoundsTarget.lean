/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under in/b43-ingham-five-eighths-gap-ratio-p500/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.GCongr.Core

namespace SharpBounds

/-- Peak Ingham Subcubic Prime-Gap Ratio max_{2 ≤ p < q ≤ 500 Consec. Primes} (q − p) / p^{5/8} ≤ C (`max_{2 <= p < q <= 500 consec primes} (q - p) / p^(5/8) <= C  (3/2 = 1.50 -> 4 / 7^(5/8) = 1.185424...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p ∈ Finset.Icc 2 500, ∀ q ∈ Finset.Icc 2 500, p < q → Nat.Prime p → Nat.Prime q → (∀ m ∈ Finset.Icc (p + 1) (q - 1), ¬ Nat.Prime m) → ((q - p : ℕ) : ℝ) / Real.rpow (p : ℝ) ((5 : ℝ) / 8) ≤ C

end SharpBounds

namespace SharpBounds

private def certificate (p : ℕ) : Prop :=
  ∃ a b : ℕ, a ≤ p ∧ p < b ∧ Nat.Prime b ∧ (100 * (b - a)) ^ 8 ≤ 119 ^ 8 * a ^ 5
private theorem table0 (p : ℕ) (hl : 2 ≤ p) (hu : p < 59) : certificate p := by
  by_cases h0 : p < 3
  · exact ⟨2, 3, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h1 : p < 5
  · exact ⟨3, 5, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h2 : p < 7
  · exact ⟨5, 7, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h3 : p < 11
  · exact ⟨7, 11, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h4 : p < 13
  · exact ⟨11, 13, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h5 : p < 17
  · exact ⟨13, 17, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h6 : p < 19
  · exact ⟨17, 19, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h7 : p < 23
  · exact ⟨19, 23, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h8 : p < 29
  · exact ⟨23, 29, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h9 : p < 31
  · exact ⟨29, 31, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h10 : p < 37
  · exact ⟨31, 37, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h11 : p < 41
  · exact ⟨37, 41, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h12 : p < 43
  · exact ⟨41, 43, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h13 : p < 47
  · exact ⟨43, 47, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h14 : p < 53
  · exact ⟨47, 53, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨53, 59, by omega, by omega, by norm_num, by norm_num⟩
private theorem table1 (p : ℕ) (hl : 59 ≤ p) (hu : p < 137) : certificate p := by
  by_cases h16 : p < 61
  · exact ⟨59, 61, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h17 : p < 67
  · exact ⟨61, 67, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h18 : p < 71
  · exact ⟨67, 71, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h19 : p < 73
  · exact ⟨71, 73, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h20 : p < 79
  · exact ⟨73, 79, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h21 : p < 83
  · exact ⟨79, 83, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h22 : p < 89
  · exact ⟨83, 89, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h23 : p < 97
  · exact ⟨89, 97, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h24 : p < 101
  · exact ⟨97, 101, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h25 : p < 103
  · exact ⟨101, 103, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h26 : p < 107
  · exact ⟨103, 107, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h27 : p < 109
  · exact ⟨107, 109, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h28 : p < 113
  · exact ⟨109, 113, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h29 : p < 127
  · exact ⟨113, 127, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h30 : p < 131
  · exact ⟨127, 131, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨131, 137, by omega, by omega, by norm_num, by norm_num⟩
private theorem table2 (p : ℕ) (hl : 137 ≤ p) (hu : p < 227) : certificate p := by
  by_cases h32 : p < 139
  · exact ⟨137, 139, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h33 : p < 149
  · exact ⟨139, 149, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h34 : p < 151
  · exact ⟨149, 151, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h35 : p < 157
  · exact ⟨151, 157, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h36 : p < 163
  · exact ⟨157, 163, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h37 : p < 167
  · exact ⟨163, 167, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h38 : p < 173
  · exact ⟨167, 173, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h39 : p < 179
  · exact ⟨173, 179, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h40 : p < 181
  · exact ⟨179, 181, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h41 : p < 191
  · exact ⟨181, 191, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h42 : p < 193
  · exact ⟨191, 193, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h43 : p < 197
  · exact ⟨193, 197, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h44 : p < 199
  · exact ⟨197, 199, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h45 : p < 211
  · exact ⟨199, 211, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h46 : p < 223
  · exact ⟨211, 223, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨223, 227, by omega, by omega, by norm_num, by norm_num⟩
private theorem table3 (p : ℕ) (hl : 227 ≤ p) (hu : p < 313) : certificate p := by
  by_cases h48 : p < 229
  · exact ⟨227, 229, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h49 : p < 233
  · exact ⟨229, 233, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h50 : p < 239
  · exact ⟨233, 239, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h51 : p < 241
  · exact ⟨239, 241, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h52 : p < 251
  · exact ⟨241, 251, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h53 : p < 257
  · exact ⟨251, 257, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h54 : p < 263
  · exact ⟨257, 263, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h55 : p < 269
  · exact ⟨263, 269, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h56 : p < 271
  · exact ⟨269, 271, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h57 : p < 277
  · exact ⟨271, 277, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h58 : p < 281
  · exact ⟨277, 281, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h59 : p < 283
  · exact ⟨281, 283, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h60 : p < 293
  · exact ⟨283, 293, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h61 : p < 307
  · exact ⟨293, 307, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h62 : p < 311
  · exact ⟨307, 311, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨311, 313, by omega, by omega, by norm_num, by norm_num⟩
private theorem table4 (p : ℕ) (hl : 313 ≤ p) (hu : p < 419) : certificate p := by
  by_cases h64 : p < 317
  · exact ⟨313, 317, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h65 : p < 331
  · exact ⟨317, 331, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h66 : p < 337
  · exact ⟨331, 337, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h67 : p < 347
  · exact ⟨337, 347, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h68 : p < 349
  · exact ⟨347, 349, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h69 : p < 353
  · exact ⟨349, 353, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h70 : p < 359
  · exact ⟨353, 359, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h71 : p < 367
  · exact ⟨359, 367, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h72 : p < 373
  · exact ⟨367, 373, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h73 : p < 379
  · exact ⟨373, 379, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h74 : p < 383
  · exact ⟨379, 383, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h75 : p < 389
  · exact ⟨383, 389, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h76 : p < 397
  · exact ⟨389, 397, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h77 : p < 401
  · exact ⟨397, 401, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h78 : p < 409
  · exact ⟨401, 409, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨409, 419, by omega, by omega, by norm_num, by norm_num⟩
private theorem table5 (p : ℕ) (hl : 419 ≤ p) (hu : p < 499) : certificate p := by
  by_cases h80 : p < 421
  · exact ⟨419, 421, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h81 : p < 431
  · exact ⟨421, 431, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h82 : p < 433
  · exact ⟨431, 433, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h83 : p < 439
  · exact ⟨433, 439, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h84 : p < 443
  · exact ⟨439, 443, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h85 : p < 449
  · exact ⟨443, 449, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h86 : p < 457
  · exact ⟨449, 457, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h87 : p < 461
  · exact ⟨457, 461, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h88 : p < 463
  · exact ⟨461, 463, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h89 : p < 467
  · exact ⟨463, 467, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h90 : p < 479
  · exact ⟨467, 479, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h91 : p < 487
  · exact ⟨479, 487, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h92 : p < 491
  · exact ⟨487, 491, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨491, 499, by omega, by omega, by norm_num, by norm_num⟩
private theorem certify (p : ℕ) (hl : 2 ≤ p) (hu : p < 499) : certificate p := by
  by_cases h0 : p < 59
  · exact table0 p (by omega) (by omega)
  by_cases h1 : p < 137
  · exact table1 p (by omega) (by omega)
  by_cases h2 : p < 227
  · exact table2 p (by omega) (by omega)
  by_cases h3 : p < 313
  · exact table3 p (by omega) (by omega)
  by_cases h4 : p < 419
  · exact table4 p (by omega) (by omega)
  exact table5 p (by omega) (by omega)
private theorem gap_of_certificate (p q : ℕ) (hpq : p < q)
    (hn : ∀ m : ℕ, p < m ∧ m < q → ¬ Nat.Prime m) (h : certificate p)
    (r : ℝ) (hr : 0 < r) (hpow : r ^ 8 = (p : ℝ) ^ 5) :
    ((q - p : ℕ) : ℝ) ≤ (119 / 100 : ℝ) * r := by
  obtain ⟨a, b, hap, hpb, hb, hgap⟩ := h
  have hqb : q ≤ b := by
    by_contra hq
    exact hn b ⟨hpb, by omega⟩ hb
  have hg : q - p ≤ b - a := by omega
  have hp : (100 * (q - p)) ^ 8 ≤ 119 ^ 8 * p ^ 5 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 100 hg) 8).trans
      (hgap.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hap 5)))
  have hreal : (100 * ((q - p : ℕ) : ℝ)) ^ 8 ≤ (119 : ℝ)^8 * (p : ℝ)^5 := by
    exact_mod_cast hp
  have hh : (100 * ((q - p : ℕ) : ℝ)) ^ 8 ≤ (119 * r)^8 := by
    simpa only [mul_pow, hpow] using hreal
  have hle : 100 * ((q - p : ℕ) : ℝ) ≤ 119 * r :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8 ≠ 0)).mp hh
  linarith

theorem target_bound : target_pred (119 / 100) := by
  intro p hp q hq hpq hprimep hprimeq hno
  have hp2 := (Finset.mem_Icc.mp hp).1
  have hq500 := (Finset.mem_Icc.mp hq).2
  have hlast : q ≤ 499 := by
    have hh : q ≠ 500 := by intro he; subst q; norm_num at hprimeq
    omega
  let r := Real.rpow (p : ℝ) ((5 : ℝ) / 8)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos hp0 _
  have hpow : r ^ 8 = (p : ℝ) ^ 5 := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hp0.le]
    norm_num
  have hn (m : ℕ) (hm : p < m ∧ m < q) : ¬ Nat.Prime m :=
    hno m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  exact (div_le_iff₀ hr).mpr
    (gap_of_certificate p q hpq hn (certify p hp2 (by omega)) r hr hpow)

end SharpBounds

#print axioms SharpBounds.target_bound
