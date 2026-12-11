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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/br/b43-bruns-quadruplet-b4-prefix-1000/ (exclude .lake/) -/


namespace SharpBounds

/-- Brun's Prime-Quadruplet Constant Prefix B₄(1000) = ∑_{p≤1000 Quadruplet} (1/p+1/(p+2)+1/(p+6)+1/(p+8)) ≥ C (`B_4(1000) >= C  (4/5 = 0.80 -> sharp 0.85347319... vs heuristic B_4 = 0.87058838)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 5 1000).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 2) ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 8))).sum (fun p => (1 : ℝ) / (p : ℝ) + (1 : ℝ) / ((p + 2 : ℕ) : ℝ) + (1 : ℝ) / ((p + 6 : ℕ) : ℝ) + (1 : ℝ) / ((p + 8 : ℕ) : ℝ)))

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

theorem target_bound : target_pred (853473194253/1000000000000) := by
  unfold target_pred
  have hf := filter_matches checkedQuad 5 1000 996 (by decide)
    (fun p hp => checkedQuad_spec p (by have := (Finset.mem_Icc.mp hp).2; omega))
  have hc : matching checkedQuad 5 996 = [821, 191, 101, 11, 5] := rfl
  rw [hf,hc]
  norm_num [List.toFinset_cons,List.toFinset_nil,Finset.sum_insert,Finset.mem_insert,
    Finset.notMem_empty,Finset.sum_singleton,Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
