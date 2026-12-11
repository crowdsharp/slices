import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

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

private def smallFactorial : ℕ := 263130836933693530167218012160000000
private theorem smallFactorial_value : (32 : ℕ).factorial = smallFactorial := by decide +kernel

-- The finite certificate uses fast coprimality tests for 32 < n < 33².
private def primeTest (n : ℕ) : Bool :=
  if 32 < n ∧ n < 1089 then decide (n.Coprime smallFactorial)
  else decide (2 ≤ n ∧ n.minFac = n)

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  by_cases hb : 32 < n ∧ n < 1089
  · rw [primeTest, ite_eq_left hb, decide_eq_true_eq, ← smallFactorial_value,
      Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro h
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      nlinarith only [hs, hb.2, Nat.mul_self_le_mul_self (show 33 ≤ n.minFac by omega)]
    · intro hp
      simpa only [hp.minFac_eq] using hb.1
  · simp only [primeTest, ite_eq_right hb, decide_eq_true_eq, Nat.prime_def_minFac]

private def checkedQuad (n : ℕ) : Bool :=
  primeTest n && (primeTest (n + 2) && (primeTest (n + 6) && primeTest (n + 8)))

private theorem checkedQuad_spec (n : ℕ) :
    checkedQuad n = true ↔ n.Prime ∧ (n + 2).Prime ∧ (n + 6).Prime ∧ (n + 8).Prime := by
  simp only [checkedQuad, Bool.and_eq_true, prime_correct]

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

set_option maxRecDepth 20000

theorem target_bound : target_pred (853473194253/1000000000000) := by
  unfold target_pred
  have hf := filter_matches checkedQuad 5 1000 996 (by decide)
    (fun p _ => checkedQuad_spec p)
  have hc : matching checkedQuad 5 996 = [821, 191, 101, 11, 5] := by decide +kernel
  rw [hf,hc]
  norm_num [List.toFinset_cons,List.toFinset_nil,Finset.sum_insert,Finset.mem_insert,
    Finset.notMem_empty,Finset.sum_singleton,Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
