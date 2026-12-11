import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22AbundantSmallestOdd945Bound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22AbundantSmallestOdd945Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ab/b22-abundant-smallest-odd-945/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: `n = 945` is odd and abundant (`2 * n < ∑ d ∈ n.divisors, d`),
    and no smaller odd positive integer is abundant (`C = 945` is exact). -/
def B22AbundantSmallestOdd945Bound (C : ℝ) : Prop :=
  ∃ n : ℕ, Odd n ∧ 2 * n < (∑ d ∈ n.divisors, d) ∧
    (∀ m : ℕ, Odd m → m < n → (∑ d ∈ m.divisors, d) ≤ 2 * m) ∧
    (n : ℝ) ≤ C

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

private theorem odd_prefix_0 : ∀ r : Fin 16, divisorTotal (2*(0 + r.val)+1) (2*(0 + r.val)+1) ≤ 2*(2*(0 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_16 : ∀ r : Fin 16, divisorTotal (2*(16 + r.val)+1) (2*(16 + r.val)+1) ≤ 2*(2*(16 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_32 : ∀ r : Fin 16, divisorTotal (2*(32 + r.val)+1) (2*(32 + r.val)+1) ≤ 2*(2*(32 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_48 : ∀ r : Fin 16, divisorTotal (2*(48 + r.val)+1) (2*(48 + r.val)+1) ≤ 2*(2*(48 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_64 : ∀ r : Fin 16, divisorTotal (2*(64 + r.val)+1) (2*(64 + r.val)+1) ≤ 2*(2*(64 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_80 : ∀ r : Fin 16, divisorTotal (2*(80 + r.val)+1) (2*(80 + r.val)+1) ≤ 2*(2*(80 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_96 : ∀ r : Fin 16, divisorTotal (2*(96 + r.val)+1) (2*(96 + r.val)+1) ≤ 2*(2*(96 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_112 : ∀ r : Fin 16, divisorTotal (2*(112 + r.val)+1) (2*(112 + r.val)+1) ≤ 2*(2*(112 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_128 : ∀ r : Fin 16, divisorTotal (2*(128 + r.val)+1) (2*(128 + r.val)+1) ≤ 2*(2*(128 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_144 : ∀ r : Fin 16, divisorTotal (2*(144 + r.val)+1) (2*(144 + r.val)+1) ≤ 2*(2*(144 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_160 : ∀ r : Fin 16, divisorTotal (2*(160 + r.val)+1) (2*(160 + r.val)+1) ≤ 2*(2*(160 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_176 : ∀ r : Fin 16, divisorTotal (2*(176 + r.val)+1) (2*(176 + r.val)+1) ≤ 2*(2*(176 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_192 : ∀ r : Fin 16, divisorTotal (2*(192 + r.val)+1) (2*(192 + r.val)+1) ≤ 2*(2*(192 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_208 : ∀ r : Fin 16, divisorTotal (2*(208 + r.val)+1) (2*(208 + r.val)+1) ≤ 2*(2*(208 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_224 : ∀ r : Fin 16, divisorTotal (2*(224 + r.val)+1) (2*(224 + r.val)+1) ≤ 2*(2*(224 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_240 : ∀ r : Fin 16, divisorTotal (2*(240 + r.val)+1) (2*(240 + r.val)+1) ≤ 2*(2*(240 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_256 : ∀ r : Fin 16, divisorTotal (2*(256 + r.val)+1) (2*(256 + r.val)+1) ≤ 2*(2*(256 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_272 : ∀ r : Fin 16, divisorTotal (2*(272 + r.val)+1) (2*(272 + r.val)+1) ≤ 2*(2*(272 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_288 : ∀ r : Fin 16, divisorTotal (2*(288 + r.val)+1) (2*(288 + r.val)+1) ≤ 2*(2*(288 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_304 : ∀ r : Fin 16, divisorTotal (2*(304 + r.val)+1) (2*(304 + r.val)+1) ≤ 2*(2*(304 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_320 : ∀ r : Fin 16, divisorTotal (2*(320 + r.val)+1) (2*(320 + r.val)+1) ≤ 2*(2*(320 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_336 : ∀ r : Fin 16, divisorTotal (2*(336 + r.val)+1) (2*(336 + r.val)+1) ≤ 2*(2*(336 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_352 : ∀ r : Fin 16, divisorTotal (2*(352 + r.val)+1) (2*(352 + r.val)+1) ≤ 2*(2*(352 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_368 : ∀ r : Fin 16, divisorTotal (2*(368 + r.val)+1) (2*(368 + r.val)+1) ≤ 2*(2*(368 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_384 : ∀ r : Fin 16, divisorTotal (2*(384 + r.val)+1) (2*(384 + r.val)+1) ≤ 2*(2*(384 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_400 : ∀ r : Fin 16, divisorTotal (2*(400 + r.val)+1) (2*(400 + r.val)+1) ≤ 2*(2*(400 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_416 : ∀ r : Fin 16, divisorTotal (2*(416 + r.val)+1) (2*(416 + r.val)+1) ≤ 2*(2*(416 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_432 : ∀ r : Fin 16, divisorTotal (2*(432 + r.val)+1) (2*(432 + r.val)+1) ≤ 2*(2*(432 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_448 : ∀ r : Fin 16, divisorTotal (2*(448 + r.val)+1) (2*(448 + r.val)+1) ≤ 2*(2*(448 + r.val)+1) := by
  decide +kernel

private theorem odd_prefix_464 : ∀ r : Fin 8, divisorTotal (2*(464 + r.val)+1) (2*(464 + r.val)+1) ≤ 2*(2*(464 + r.val)+1) := by
  decide +kernel

private abbrev oddBound (k : ℕ) : Prop := divisorTotal (2*k+1) (2*k+1) ≤ 2*(2*k+1)

private theorem apply_block {base width j : ℕ}
    (block : ∀ r : Fin width, oddBound (base + r.val)) (lo : base ≤ j) (hi : j < base + width) :
    oddBound j := by
  simpa only [show base + (j-base) = j by omega] using block ⟨j-base, by omega⟩

private theorem odd_prefix (j : ℕ) (hj0 : 0 ≤ j) (hj1 : j < 472) :
    divisorTotal (2*j+1) (2*j+1) ≤ 2*(2*j+1) := by
  by_cases h16 : j < 16
  · exact apply_block (base := 0) (j := j) odd_prefix_0 (by omega) (by omega)
  by_cases h32 : j < 32
  · exact apply_block (base := 16) (j := j) odd_prefix_16 (by omega) (by omega)
  by_cases h48 : j < 48
  · exact apply_block (base := 32) (j := j) odd_prefix_32 (by omega) (by omega)
  by_cases h64 : j < 64
  · exact apply_block (base := 48) (j := j) odd_prefix_48 (by omega) (by omega)
  by_cases h80 : j < 80
  · exact apply_block (base := 64) (j := j) odd_prefix_64 (by omega) (by omega)
  by_cases h96 : j < 96
  · exact apply_block (base := 80) (j := j) odd_prefix_80 (by omega) (by omega)
  by_cases h112 : j < 112
  · exact apply_block (base := 96) (j := j) odd_prefix_96 (by omega) (by omega)
  by_cases h128 : j < 128
  · exact apply_block (base := 112) (j := j) odd_prefix_112 (by omega) (by omega)
  by_cases h144 : j < 144
  · exact apply_block (base := 128) (j := j) odd_prefix_128 (by omega) (by omega)
  by_cases h160 : j < 160
  · exact apply_block (base := 144) (j := j) odd_prefix_144 (by omega) (by omega)
  by_cases h176 : j < 176
  · exact apply_block (base := 160) (j := j) odd_prefix_160 (by omega) (by omega)
  by_cases h192 : j < 192
  · exact apply_block (base := 176) (j := j) odd_prefix_176 (by omega) (by omega)
  by_cases h208 : j < 208
  · exact apply_block (base := 192) (j := j) odd_prefix_192 (by omega) (by omega)
  by_cases h224 : j < 224
  · exact apply_block (base := 208) (j := j) odd_prefix_208 (by omega) (by omega)
  by_cases h240 : j < 240
  · exact apply_block (base := 224) (j := j) odd_prefix_224 (by omega) (by omega)
  by_cases h256 : j < 256
  · exact apply_block (base := 240) (j := j) odd_prefix_240 (by omega) (by omega)
  by_cases h272 : j < 272
  · exact apply_block (base := 256) (j := j) odd_prefix_256 (by omega) (by omega)
  by_cases h288 : j < 288
  · exact apply_block (base := 272) (j := j) odd_prefix_272 (by omega) (by omega)
  by_cases h304 : j < 304
  · exact apply_block (base := 288) (j := j) odd_prefix_288 (by omega) (by omega)
  by_cases h320 : j < 320
  · exact apply_block (base := 304) (j := j) odd_prefix_304 (by omega) (by omega)
  by_cases h336 : j < 336
  · exact apply_block (base := 320) (j := j) odd_prefix_320 (by omega) (by omega)
  by_cases h352 : j < 352
  · exact apply_block (base := 336) (j := j) odd_prefix_336 (by omega) (by omega)
  by_cases h368 : j < 368
  · exact apply_block (base := 352) (j := j) odd_prefix_352 (by omega) (by omega)
  by_cases h384 : j < 384
  · exact apply_block (base := 368) (j := j) odd_prefix_368 (by omega) (by omega)
  by_cases h400 : j < 400
  · exact apply_block (base := 384) (j := j) odd_prefix_384 (by omega) (by omega)
  by_cases h416 : j < 416
  · exact apply_block (base := 400) (j := j) odd_prefix_400 (by omega) (by omega)
  by_cases h432 : j < 432
  · exact apply_block (base := 416) (j := j) odd_prefix_416 (by omega) (by omega)
  by_cases h448 : j < 448
  · exact apply_block (base := 432) (j := j) odd_prefix_432 (by omega) (by omega)
  by_cases h464 : j < 464
  · exact apply_block (base := 448) (j := j) odd_prefix_448 (by omega) (by omega)
  exact apply_block (base := 464) (j := j) odd_prefix_464 (by omega) (by omega)

theorem target_bound : B22AbundantSmallestOdd945Bound (945) := by
  refine ⟨945,by norm_num [Nat.odd_iff],?_,?_,by norm_num⟩
  · change 2*945 < (945:ℕ).divisors.sum id
    rw [← divisorTotal_divisors (by decide : 0 < 945)]
    decide +kernel
  · intro m hm hlt
    obtain ⟨j,rfl⟩ := hm
    change (2*j+1).divisors.sum id ≤ 2*(2*j+1)
    rw [← divisorTotal_divisors (by omega : 0 < 2*j+1)]
    exact odd_prefix j (by omega) (by omega)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
