/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under le/b37-lehmer-dual-totient-divisibility-count-1000/ (exclude .lake/) -/

import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum.Ineq

/- @donor: structural-totient-fuel | Computes Euler totients up to 4096 using bounded trial division and primitive recursion. -/
section CrowdSharpDonor
namespace StructuralTotient

def scanDivisor (n p : ℕ) : ℕ → ℕ
| 0 => n
| fuel+1 => if n%p = 0 then p else scanDivisor n (p+1) fuel

private theorem scanDivisor_spec (n p fuel : ℕ) (hp : 2 ≤ p) (hle : p ≤ n.minFac) :
    scanDivisor n p fuel = if n.minFac < p+fuel then n.minFac else n := by
  induction fuel generalizing p with
  | zero => simp only [scanDivisor,Nat.add_zero,ite_eq_right (not_lt.mpr hle)]
  | succ k ih =>
    by_cases h : p = n.minFac
    · subst p
      rw [scanDivisor, ite_eq_left (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))]
      exact (ite_eq_left (by omega)).symm
    · have hd : ¬ p ∣ n := fun hD => h (hle.antisymm (Nat.minFac_le_of_dvd hp hD))
      have hr : n%p ≠ 0 := fun hR => hd (Nat.dvd_of_mod_eq_zero hR)
      rw [scanDivisor, ite_eq_right hr, ih (p+1) (by omega) (by omega)]
      have hEq : p+1+k = p+(k+1) := by omega
      rw [hEq]

theorem scanDivisor_minFac (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 4096) :
    scanDivisor n 2 63 = n.minFac := by
  have hprime : n.minFac.Prime := Nat.minFac_prime (by omega)
  rw [scanDivisor_spec n 2 63 le_rfl hprime.two_le]
  split_ifs with he
  · rfl
  · by_contra h
    have hp : ¬ n.Prime := fun hP => h hP.minFac_eq.symm
    have hb := Nat.minFac_sq_le_self (show 0<n by omega) hp
    have hl : 65 ≤ n.minFac := by omega
    have ht := Nat.pow_le_pow_left hl 2
    omega

def totientFuel : ℕ → ℕ → ℕ
| 0, _ => 0
| fuel+1, n =>
  if n < 2 then n
  else
    let p := scanDivisor n 2 63
    let m := n/p
    (if m % p = 0 then p else p-1) * totientFuel fuel m

private theorem totientFuel_spec (fuel n : ℕ) (hn : n ≤ fuel) (hN : n ≤ 4096) :
    totientFuel fuel n = n.totient := by
  induction fuel generalizing n with
  | zero =>
    have hz : n=0 := by omega
    subst n
    exact Nat.totient_zero.symm
  | succ fuel ih =>
    by_cases h : n < 2
    · have hd : n=0 ∨ n=1 := by omega
      rcases hd with rfl | rfl
      · exact Nat.totient_zero.symm
      · exact Nat.totient_one.symm
    · have hf := scanDivisor_minFac n (by omega) hN
      have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hm : n/n.minFac < n := Nat.div_lt_self (by omega) hp.one_lt
      have he : n.minFac*(n/n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      rw [totientFuel, ite_eq_right h, hf]
      dsimp only
      rw [ih (n/n.minFac) (by omega) (by omega)]
      by_cases hd : n.minFac ∣ n/n.minFac
      · rw [ite_eq_left (Nat.mod_eq_zero_of_dvd hd), ← Nat.totient_mul_of_dvd hd,he]
      · have hh : n/n.minFac%n.minFac ≠ 0 := fun hz => hd (Nat.dvd_of_mod_eq_zero hz)
        rw [ite_eq_right hh, ← Nat.totient_mul_of_prime_of_not_dvd hp hd, he]

theorem certifiedTotient {n : ℕ} (h : n ≤ 4096) : totientFuel n n = n.totient :=
  totientFuel_spec n n le_rfl h

example : (15 : ℕ).totient = 8 := (certifiedTotient (n := 15) (by decide)).symm.trans rfl

end StructuralTotient
end CrowdSharpDonor
/- @end_donor -/

private def matching (test : ℕ → Bool) (a k : ℕ) : List ℕ :=
  ((List.range' a k).reverse).filter test

private theorem matching_spec (test : ℕ → Bool) (a k n : ℕ) :
    n ∈ matching test a k ↔ a ≤ n ∧ n < a + k ∧ test n = true := by
  simp only [matching, List.mem_filter, List.mem_reverse, List.mem_range', one_mul]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, ht⟩
    exact ⟨by omega, by omega, ht⟩
  · rintro ⟨ha, hk, ht⟩
    exact ⟨⟨n - a, by omega, by omega⟩, ht⟩

private theorem filter_matches {P : ℕ → Prop} [DecidablePred P] (test : ℕ → Bool)
    (a b k : ℕ) (he : a+k=b+1)
    (hs : ∀ n ∈ Finset.Icc a b, test n = true ↔ P n) :
    ((Finset.Icc a b).filter P) = (matching test a k).toFinset := by
  ext n
  rw [Finset.mem_filter,List.mem_toFinset,matching_spec]
  constructor
  · rintro ⟨hn,hP⟩
    have h := Finset.mem_Icc.mp hn
    exact ⟨h.1,by omega,(hs n hn).2 hP⟩
  · rintro ⟨hl,hu,hT⟩
    have hn : n ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hl,by omega⟩
    exact ⟨hn,(hs n hn).1 hT⟩

private def dualLehmerCheck (n : ℕ) : Bool :=
  decide (StructuralTotient.scanDivisor n 2 63 ≠ n) &&
    decide (StructuralTotient.totientFuel n n ∣ n + 1)

private theorem dualLehmerCheck_iff {n : ℕ} (hn : 4 ≤ n) (hN : n ≤ 1000) :
    dualLehmerCheck n = true ↔ ¬ n.Prime ∧ n.totient ∣ n + 1 := by
  rw [dualLehmerCheck, StructuralTotient.scanDivisor_minFac n (by omega) (by omega),
    StructuralTotient.certifiedTotient (by omega : n ≤ 4096)]
  simp [Nat.prime_def_minFac, show 2 ≤ n by omega]


namespace SharpBounds

/-- Count of Composite Dual-Lehmer Solutions n ≤ 1000 Satisfying φ(n) ∣ (n + 1) ≤ C (`|{4 <= n <= 1000 composite : phi(n) | (n + 1)}| <= C  (exact count = 2: n = 15 and n = 255)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 4 1000).filter (fun n => ¬ Nat.Prime n ∧ Nat.totient n ∣ (n + 1))).card : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred 2 := by
  unfold target_pred
  have hf := filter_matches dualLehmerCheck 4 1000 997 (by decide)
    (fun n hn => dualLehmerCheck_iff (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)
  have hpair : matching dualLehmerCheck 4 997 = [255, 15] := by decide +kernel
  rw [hf, hpair]
  have hcard : ([255, 15] : List ℕ).toFinset.card = 2 := by decide
  rw [hcard]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
