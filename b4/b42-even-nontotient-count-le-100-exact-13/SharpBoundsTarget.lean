import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ev/b42-even-nontotient-count-le-100-exact-13/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Count of Even Nontotients #{1 ≤ k ≤ 50 : ∀ n, φ(n) ≠ 2k} ≥ C in [2, 100] (`|{1 <= k <= 50 : forall n in [1..600], phi(n) != 2*k}| >= C  (10 -> sharp 13)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 50).filter (fun k => ∀ n ∈ Finset.Icc 1 600, Nat.totient n ≠ 2 * k)).card : ℕ) : ℝ)

private def scanDivisor (n p : ℕ) : ℕ → ℕ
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

private theorem scanDivisor_minFac (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 4096) :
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

private def totientFuel : ℕ → ℕ → ℕ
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

private def checkedTotient (n : ℕ) : ℕ := totientFuel n n

private theorem checkedTotient_spec (n : ℕ) (h : n ≤ 4096) :
    checkedTotient n = n.totient := totientFuel_spec n n le_rfl h

private def countTotient (m : ℕ) : ℕ → ℕ
| 0 => 0
| n+1 => countTotient m n + if checkedTotient (n+1) = m then 1 else 0

private theorem countTotient_spec (m n : ℕ) (h : n ≤ 4096) :
    countTotient m n = ((Finset.Icc 1 n).filter (fun i => i.totient = m)).card := by
  induction n with
  | zero => rw [countTotient, Finset.Icc_eq_empty_of_lt (by decide),Finset.filter_empty,Finset.card_empty]
  | succ n ih =>
    have hI : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext j
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    rw [countTotient, ih (by omega), checkedTotient_spec _ h, hI, Finset.filter_insert]
    split_ifs with he
    · rw [Finset.card_insert_of_notMem]
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    · rw [add_zero]

set_option maxRecDepth 8192

theorem target_bound : target_pred (13) := by
  unfold target_pred
  let S : Finset ℕ := {7,13,17,19,25,31,34,37,38,43,45,47,49}
  have hS : S.card = 13 := by decide
  have hzero (k : ℕ) (hk : k ∈ S) : countTotient (2*k) 600 = 0 := by
    simp only [S,Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hsub : S ⊆ (Finset.Icc 1 50).filter (fun k =>
      ∀ n ∈ Finset.Icc 1 600, n.totient ≠ 2*k) := by
    intro k hk
    have hr : k ∈ Finset.Icc 1 50 := by
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine Finset.mem_filter.mpr ⟨hr,?_⟩
    intro n hn he
    have hcount := hzero k hk
    rw [countTotient_spec _ _ (by decide),Finset.card_eq_zero] at hcount
    have hmem : n ∈ (Finset.Icc 1 600).filter (fun i => i.totient = 2*k) := Finset.mem_filter.mpr ⟨hn,he⟩
    rw [hcount] at hmem
    exact Finset.notMem_empty _ hmem
  have h := Finset.card_le_card hsub
  rw [hS] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
