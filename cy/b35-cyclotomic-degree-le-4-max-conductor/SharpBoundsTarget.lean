import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cy/b35-cyclotomic-degree-le-4-max-conductor/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximum Cyclotomic Conductor n ≥ 1 Whose Cyclotomic Field ℚ(ζ_n) Has Degree φ(n) ≤ 4 Over ℚ (`max {n >= 1 : phi(n) <= 4} = C = 12  (phi(n) <= 4 for n in {1,2,3,4,5,6,8,10,12})`). -/
def target_pred (C : ℝ) : Prop :=
  (∃ n : ℕ, 1 ≤ n ∧ (C ≤ (n : ℝ)) ∧ Nat.totient n ≤ 4) ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 200 → (C < (n : ℝ)) → 4 < Nat.totient n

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

set_option maxRecDepth 4096 in
private theorem check13To200 :
    (List.range' 13 188).all (fun n => decide (4 < checkedTotient n)) = true := rfl

theorem target_bound : target_pred (12) := by
  refine ⟨⟨12, by decide, le_rfl, by decide⟩, ?_⟩
  intro n _ hhi hlo
  have h12 : 12 < n := by exact_mod_cast hlo
  have hc := List.all_eq_true.mp check13To200 n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  have h : 4 < checkedTotient n := of_decide_eq_true hc
  rwa [checkedTotient_spec n (by omega)] at h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
