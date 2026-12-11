/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_wall_sun_sun_pisano_period_p_divisibility/ -/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Lagrange–Lucas Pisano Divisibility Theorem (p | F_{p − (p/5)} for All Primes p ≠ 2, 5) (`lemma-wall-sun-sun-pisano-period-p-divisibility`): In 𝔽_{p²}, √5 ∈ 𝔽_p when p ≡ ±1 (mod 5) (so φ^p = φ, ψ^p = ψ ⇒ F_{p−1} ≡ 0 mod p) and √5^p = −√5 when p ≡ ±2 (mod 5) (so φ^p = ψ, ψ^p = φ ⇒ F_{p+1} ≡ 0 mod p). -/
def lemma_wall_sun_sun_pisano_period_p_divisibility_spec : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ≠ 5 →
    p ∣ Nat.fib (if p % 5 = 1 ∨ p % 5 = 4 then p - 1 else p + 1)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem five_table (a c : ℤ) (ha : (a : ZMod 5) ≠ 0)
    (hc : c = 1 ∨ c = -1) (he : (a : ZMod 5) ^ (5/2) = (c : ZMod 5)) :
    legendreSym 5 a = c := by
  rcases legendreSym.eq_one_or_neg_one 5 ha with h | h <;> rcases hc with rfl | rfl
  · exact h
  · have hp := legendreSym.eq_pow 5 a
    rw [h,he] at hp
    exact ((by decide : (1 : ZMod 5) ≠ -1) (by simpa using hp)).elim
  · have hp := legendreSym.eq_pow 5 a
    rw [h,he] at hp
    exact ((by decide : (-1 : ZMod 5) ≠ 1) (by simpa using hp)).elim
  · exact h

private theorem sign_five (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5) :
    legendreSym p 5 = if p%5=1 ∨ p%5=4 then 1 else -1 := by
  have hp : Nat.Prime p := Fact.out
  have hr : p % 5 < 5 := Nat.mod_lt _ (by decide)
  have hr0 : p % 5 ≠ 0 := by
    intro h
    have hd : 5 ∣ p := Nat.dvd_iff_mod_eq_zero.2 h
    rcases (Nat.dvd_prime hp).1 hd with h | h
    · omega
    · exact h5 h.symm
  have hqr : legendreSym p (5 : ℤ) = legendreSym 5 (p : ℤ) :=
    legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (by decide) h2
  rw [hqr, legendreSym.mod 5]
  have hcast : (p : ℤ) % ((5 : ℕ) : ℤ) = ((p%5 : ℕ) : ℤ) := by omega
  rw [hcast]
  generalize p % 5 = r at hr hr0 ⊢
  interval_cases r
  · exact (hr0 rfl).elim
  · simp
  · exact five_table 2 (-1) (by decide) (Or.inr rfl) (by decide)
  · exact five_table 3 (-1) (by decide) (Or.inr rfl) (by decide)
  · exact five_table 4 1 (by decide) (Or.inl rfl) (by decide)

theorem target_lemma : lemma_wall_sun_sun_pisano_period_p_divisibility_spec := by
  intro p hp h2 h5
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let ι : ZMod p →+* K := algebraMap _ _
  have hι : Function.Injective ι := ι.injective
  have hn (q : ℕ) (hq : q.Prime) (hne : p ≠ q) : (q : K) ≠ 0 := by
    intro h0
    have hz : (q : ZMod p) = 0 := hι (by simpa using h0)
    have hd := (ZMod.natCast_eq_zero_iff q p).1 hz
    exact hne ((Nat.dvd_prime hq).1 hd |>.resolve_left hp.ne_one)
  have ht : (2 : K) ≠ 0 := hn 2 (by decide) h2
  have hf : (5 : K) ≠ 0 := hn 5 (by decide) h5
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (5 : K) (by decide : 0 < (2:ℕ))
  have hsn : s ≠ 0 := fun h => hf (by simpa [h] using hs.symm)
  let a : K := (1+s)/2
  let b : K := (1-s)/2
  have ha : a^2 = a+1 := by
    dsimp [a]
    field_simp [ht]
    linear_combination hs
  have hb : b^2 = b+1 := by
    dsimp [b]
    field_simp [ht]
    linear_combination hs
  have hab : a-b = s := by dsimp [a,b]; field_simp [ht]; ring
  have hprod : a*b = -1 := by
    dsimp [a,b]
    field_simp [ht]
    linear_combination -hs
  have han : a ≠ 0 := by intro h; simp [h] at hprod
  have hbn : b ≠ 0 := by intro h; simp [h] at hprod
  have step (z : K) (hz : z^2=z+1) (n : ℕ) : z^(n+2) = z^n + z^(n+1) := by
    rw [pow_add, hz, pow_succ]
    ring
  have binet (n : ℕ) : a^n-b^n = s*(Nat.fib n : K) := by
    suffices ∀ n : ℕ, a^n-b^n = s*(Nat.fib n : K) ∧
        a^(n+1)-b^(n+1) = s*(Nat.fib (n+1) : K) from (this n).1
    intro n
    induction n with
    | zero => simp [hab]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change a^(n+2)-b^(n+2) = s*(Nat.fib (n+2) : K)
      rw [step a ha, step b hb, Nat.fib_add_two, Nat.cast_add, mul_add, ← ih.1, ← ih.2]
      ring
  have heul : ((legendreSym p 5 : ℤ) : K) = (5 : K)^(p/2) := by
    have h := congrArg ι (legendreSym.eq_pow p 5)
    change ι ((legendreSym p 5 : ℤ) : ZMod p) = ι (((5 : ℤ) : ZMod p)^(p/2)) at h
    simp only [map_intCast, map_pow] at h
    simpa only [Int.cast_ofNat] using h
  have ho : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).2 h2
  have hsplit : p = 2 * (p/2) + 1 := by omega
  have hsPow : s^p = ((legendreSym p 5 : ℤ) : K)*s := by
    calc
      _ = s^(2*(p/2)+1) := congrArg (fun n : ℕ => s^n) hsplit
      _ = (s^2)^(p/2)*s := by rw [pow_succ, pow_mul]
      _ = _ := by rw [hs, heul]
  have htwoPow : (2 : K)^p = 2 := by
    have h := congrArg ι (ZMod.pow_card ((2 : ℕ) : ZMod p))
    change ι (((2 : ℕ) : ZMod p)^p) = ι ((2 : ℕ) : ZMod p) at h
    simp only [map_natCast, map_pow] at h
    exact h
  have key (n : ℕ) (he : a^n = b^n) : p ∣ Nat.fib n := by
    have hz : (Nat.fib n : K) = 0 := by
      apply (mul_eq_zero.1 _).resolve_left hsn
      rw [← binet, he, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).1 (hι (by simpa using hz))
  have leg := sign_five p h2 h5
  split_ifs at leg ⊢ with hr
  · have hpow : s^p=s := by simpa [leg] using hsPow
    have hpA : a^p=a := by simp [a, div_pow, add_pow_char, hpow, htwoPow]
    have hpB : b^p=b := by simp [b, div_pow, sub_pow_char, hpow, htwoPow]
    apply key
    have hh : p-1+1=p := by omega
    have pow1 (z : K) (hz : z ≠ 0) (he : z^p=z) : z^(p-1)=1 := by
      apply mul_right_cancel₀ hz
      rwa [← pow_succ, hh, one_mul]
    rw [pow1 a han hpA, pow1 b hbn hpB]
  · have hpow : s^p = -s := by simpa [leg] using hsPow
    have hpA : a^p=b := by simp [a,b, div_pow, add_pow_char, hpow, htwoPow, sub_eq_add_neg]
    have hpB : b^p=a := by simp [a,b, div_pow, sub_pow_char, hpow, htwoPow]
    apply key
    simp only [pow_succ _ p, hpA, hpB, mul_comm]

#print axioms target_lemma

end CrowdSharp.Lemmas
