import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tw/b37-twin-prime-pairs-count-le-1000-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Twin Prime Pair Count π₂(1000) = #{p ≤ 998 : p and p + 2 Prime} ≥ C (`pi_2(1000) = |{p <= 998 prime : p + 2 prime}| >= C  (exact count = 35 twin pairs)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 2 998).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2))).card : ℕ) : ℝ)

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

private theorem scanDivisor_minFac (n : ℕ) (hn : 2 ≤ n) (hN : n ≤ 6400) :
    scanDivisor n 2 79 = n.minFac := by
  have hprime : n.minFac.Prime := Nat.minFac_prime (by omega)
  rw [scanDivisor_spec n 2 79 le_rfl hprime.two_le]
  split_ifs with he
  · rfl
  · by_contra h
    have hp : ¬ n.Prime := fun hP => h hP.minFac_eq.symm
    have hb := Nat.minFac_sq_le_self (show 0<n by omega) hp
    have hl : 81 ≤ n.minFac := by omega
    have ht := Nat.pow_le_pow_left hl 2
    omega

private def checkedPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (scanDivisor n 2 79 = n)

private theorem checkedPrime_spec (n : ℕ) (h : n ≤ 6400) :
    checkedPrime n = true ↔ n.Prime := by
  by_cases h₂ : 2 ≤ n
  · simp only [checkedPrime,Bool.and_eq_true,decide_eq_true_eq,scanDivisor_minFac n h₂ h,
      h₂,true_and,Nat.prime_def_minFac]
  · simp only [checkedPrime,Bool.and_eq_true,decide_eq_true_eq,Nat.prime_def_minFac,h₂,false_and]

private def checkedTwin (n : ℕ) : Bool := checkedPrime n && checkedPrime (n+2)

private def checkedQuad (n : ℕ) : Bool :=
  checkedPrime n && (checkedPrime (n+2) && (checkedPrime (n+6) && checkedPrime (n+8)))

private theorem checkedTwin_spec (n : ℕ) (h : n+2 ≤ 6400) :
    checkedTwin n = true ↔ n.Prime ∧ (n+2).Prime := by
  rw [checkedTwin,Bool.and_eq_true,checkedPrime_spec _ (by omega),checkedPrime_spec _ h]

private theorem checkedQuad_spec (n : ℕ) (h : n+8 ≤ 6400) :
    checkedQuad n = true ↔ n.Prime ∧ (n+2).Prime ∧ (n+6).Prime ∧ (n+8).Prime := by
  simp only [checkedQuad,Bool.and_eq_true,checkedPrime_spec n (by omega),
    checkedPrime_spec (n+2) (by omega),checkedPrime_spec (n+6) (by omega),checkedPrime_spec (n+8) h]

private def matching (test : ℕ → Bool) (a : ℕ) : ℕ → List ℕ
| 0 => []
| k+1 => if test (a+k) then (a+k)::matching test a k else matching test a k

private theorem matching_spec (test : ℕ → Bool) (a k n : ℕ) :
    n ∈ matching test a k ↔ a ≤ n ∧ n < a+k ∧ test n = true := by
  induction k with
  | zero =>
    constructor
    · intro h
      exact (List.not_mem_nil h).elim
    · rintro ⟨h₁,h₂,_⟩
      omega
  | succ k ih =>
    rw [matching]
    by_cases ht : test (a+k)=true
    · rw [ite_eq_left ht]
      constructor
      · intro h
        rcases List.mem_cons.mp h with hEq | hRest
        · subst n
          exact ⟨by omega,by omega,ht⟩
        · obtain ⟨hl,hu,hT⟩ := ih.mp hRest
          exact ⟨hl,by omega,hT⟩
      · rintro ⟨hl,hu,hT⟩
        by_cases hEq : n=a+k
        · exact List.mem_cons.mpr (.inl hEq)
        · exact List.mem_cons.mpr (.inr (ih.mpr ⟨hl,by omega,hT⟩))
    · rw [ite_eq_right ht,ih]
      constructor
      · rintro ⟨hl,hu,hT⟩
        exact ⟨hl,by omega,hT⟩
      · rintro ⟨hl,hu,hT⟩
        have hne : n ≠ a+k := fun hEq => ht (hEq ▸ hT)
        exact ⟨hl,by omega,hT⟩

private theorem matching_append (test : ℕ → Bool) (a k l : ℕ) :
    matching test a (k+l) = matching test (a+k) l ++ matching test a k := by
  induction l with
  | zero => simp only [Nat.add_zero,matching,List.nil_append]
  | succ l ih =>
    rw [Nat.add_succ,matching,matching,show a+(k+l)=a+k+l by omega,ih]
    split_ifs <;> rfl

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

set_option maxRecDepth 20000

theorem target_bound : target_pred (35) := by
  unfold target_pred
  have hf := filter_matches checkedTwin 2 998 997 (by decide)
    (fun p hp => checkedTwin_spec p (by have := (Finset.mem_Icc.mp hp).2; omega))
  have hc : matching checkedTwin 2 997 = [881, 857, 827, 821, 809, 659, 641, 617, 599, 569, 521, 461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] := rfl
  have hN : ([881, 857, 827, 821, 809, 659, 641, 617, 599, 569, 521, 461, 431, 419, 347, 311, 281, 269, 239, 227, 197, 191, 179, 149, 137, 107, 101, 71, 59, 41, 29, 17, 11, 5, 3] : List ℕ).toFinset.card = 35 := by decide
  rw [hf,hc,hN]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
