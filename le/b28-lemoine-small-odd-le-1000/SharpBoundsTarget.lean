import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

namespace LemoineConjectureDag.BitsetPrefix

private def width : ℕ := 1000001

/-- Bits at 0, d, 2d, ..., (2^h-1)d. -/
private def ray (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 =>
    let mask := ray d h
    mask ||| (mask <<< (d*2^h))

private theorem ray_complete (d h t : ℕ) (ht : t < 2^h) :
    (ray d h).testBit (d*t) = true := by
  induction h generalizing t with
  | zero =>
    have he : t = 0 := by simp at ht; omega
    simp [ray,he]
  | succ h ih =>
    simp only [ray,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq]
    by_cases hs : t < 2^h
    · exact Or.inl (ih t hs)
    · have hle : 2^h ≤ t := by omega
      have hn : t-2^h < 2^h := by rw [pow_succ] at ht; omega
      refine Or.inr ⟨Nat.mul_le_mul_left d hle, ?_⟩
      rw [← Nat.mul_sub_left_distrib]
      exact ih _ hn

private def multiples (d : ℕ) : ℕ :=
  ray d (Nat.log 2 (width/d)+1) <<< ((d*d-1)/2)

private theorem multiples_complete (d t : ℕ) (hd : 0 < d) (ht : d*t ≤ width) :
    (multiples d).testBit ((d*d-1)/2+d*t) = true := by
  have htd : t ≤ width/d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
  have hq := htd.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) (width/d))
  simp only [multiples,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.add_sub_cancel_left]
  exact ⟨by omega,ray_complete d _ t hq⟩

private def oddTrialDivisors : List ℕ :=
  (List.range 706).map (fun i => 2*i+3)

private theorem mem_trial_divisors (d : ℕ) (hlo : 3 ≤ d) (hhi : d ≤ 1413)
    (hodd : d%2=1) : d ∈ oddTrialDivisors := by
  refine List.mem_map.mpr ⟨(d-3)/2, List.mem_range.mpr (by omega), ?_⟩
  omega

private def composites : List ℕ → ℕ
  | [] => 0
  | d::ds => multiples d ||| composites ds

private theorem composite_bits (ds : List ℕ) (d i : ℕ) (hm : d ∈ ds)
    (h : (multiples d).testBit i = true) : (composites ds).testBit i = true := by
  induction ds with
  | nil => simp at hm
  | cons e ds ih =>
    simp only [composites,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hm with rfl | he
    · exact Or.inl h
    · exact Or.inr (ih he)

private def primes : ℕ :=
  ((2^width-1) ^^^ (composites oddTrialDivisors ||| 1)) % 2^width

private theorem primes_sound (i : ℕ) (h : primes.testBit i = true) : (2*i+1).Prime := by
  simp only [primes,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at h
  have hi : i < width := h.1
  have hfalse : (composites oddTrialDivisors ||| 1).testBit i = false := by
    have hb := h.2
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one] at hb
    simpa [hi] using hb
  rw [Nat.testBit_or,Bool.or_eq_false_iff] at hfalse
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hfalse
  let p := 2*i+1
  change p.Prime
  by_contra hn
  let d := p.minFac
  have pd : d.Prime := Nat.minFac_prime (by dsimp [p]; omega)
  have dsq : d*d ≤ p := by simpa [d,pow_two] using Nat.minFac_sq_le_self (by dsimp [p]; omega) hn
  obtain ⟨m,hm⟩ := Nat.minFac_dvd p
  change p = d*m at hm
  have hdle : d ≤ m :=
    Nat.le_of_mul_le_mul_left (hm ▸ dsq) pd.pos
  have hodd : Odd p := ⟨i,rfl⟩
  rw [hm,Nat.odd_mul] at hodd
  have hdres := Nat.odd_iff.mp hodd.1
  have hmres := Nat.odd_iff.mp hodd.2
  have hd2 := pd.two_le
  have hdhi : d ≤ 1413 := by
    have hi' : i < 1000001 := hi
    have hp' : p ≤ 2000001 := by dsimp [p]; omega
    by_contra! he
    have hp1415 : 1415 ≤ d := by omega
    have hd' := Nat.mul_le_mul hp1415 hp1415
    omega
  have hdmem := mem_trial_divisors d (by omega) hdhi hdres
  let t := (m-d)/2
  have hre : m = d+2*t := by dsimp [t]; omega
  have hbase : 2*((d*d-1)/2)+1 = d*d := by
    have hod := Nat.odd_iff.mp (Nat.odd_mul.mpr ⟨hodd.1,hodd.1⟩)
    omega
  have he : p = d*d+2*(d*t) := by rw [hm,hre]; ring
  have hindex : i = (d*d-1)/2+d*t := by dsimp [p] at he; omega
  have hmul : d*t ≤ width := by omega
  have hhit := multiples_complete d t pd.pos hmul
  rw [← hindex] at hhit
  exact Bool.noConfusion (hfalse.1.symm.trans (composite_bits _ _ _ hdmem hhit))

private def shifts (mask : ℕ) : List ℕ → ℕ
  | [] => 0
  | q::qs => (mask <<< q) ||| shifts mask qs

private theorem shifts_sound (mask i : ℕ) (qs : List ℕ)
    (h : (shifts mask qs).testBit i = true) :
    ∃ q ∈ qs, q ≤ i ∧ mask.testBit (i-q) = true := by
  induction qs with
  | nil => simp [shifts] at h
  | cons q qs ih =>
    simp only [shifts,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨he,hh⟩ | htail
    · exact ⟨q,List.mem_cons_self,he,hh⟩
    · obtain ⟨u,hu,hk,ht⟩ := ih htail
      exact ⟨u,List.mem_cons_of_mem _ hu,hk,ht⟩

private def shiftsByPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
   137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
   313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509, 547, 619]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
private theorem shifts_prime (q : ℕ) (hq : q ∈ shiftsByPrimes) : q.Prime := by
  simp only [shiftsByPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
private def covered : ℕ := (shifts primes shiftsByPrimes) % 2^width

private def expected : ℕ := (2^width - 1) ^^^ 7

set_option exponentiation.threshold 1200000 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem checked : covered = expected := by decide +kernel

theorem lemoine_through_2000001 (n : ℕ) (hn : 7 ≤ n) (hupper : n ≤ 2000001)
    (hodd : n % 2 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + 2 * q := by
  let i := (n - 1) / 2
  have hin : n = 2*i+1 := by dsimp [i]; omega
  have hi : i < width := by dsimp [width]; omega
  have hi3 : ¬i < 3 := by omega
  have hb : covered.testBit i = true := by
    rw [checked, expected, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      show (7 : ℕ) = 2^3-1 by decide, Nat.testBit_two_pow_sub_one]
    simp [hi, hi3]
  simp only [covered, Nat.testBit_mod_two_pow, Bool.and_eq_true] at hb
  obtain ⟨q, hq, hqi, hp⟩ := shifts_sound _ _ _ hb.2
  refine ⟨2*(i-q)+1, q, primes_sound _ hp, shifts_prime q hq, ?_⟩
  omega

end LemoineConjectureDag.BitsetPrefix

namespace SharpBounds

/-- Locked Mathlib-bound specification for b28-lemoine-small-odd-le-1000. -/
def target_pred (C : ℝ) : Prop :=
  7 ≤ C ∧ ∀ N : ℕ, 7 ≤ N → (N : ℝ) ≤ C → Odd N → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + 2 * q = N


theorem target_bound : target_pred (2000001 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn hupper hodd
  have hnUpper : n ≤ 2000001 := by exact_mod_cast hupper
  have hnOdd : n % 2 = 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  obtain ⟨p, q, hp, hq, he⟩ :=
    LemoineConjectureDag.BitsetPrefix.lemoine_through_2000001 n hn hnUpper hnOdd
  exact ⟨p, q, hp, hq, he.symm⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
