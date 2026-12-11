import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.FibonacciPrimeIndicesLe100CountBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : FibonacciPrimeIndicesLe100CountBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fi/fibonacci-prime-indices-le100-count/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Verified Fibonacci Prime Indices in [1, 100] (#{1 ≤ k ≤ 100 : F_k Prime} = C = 12) (`fibonacci-prime-indices-le100-count`):
    Exact count C = 12 of indices 1 <= k <= 100 for which the Fibonacci number F_k is prime. -/
def FibonacciPrimeIndicesLe100CountBound (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 1 100).filter (fun k => Nat.Prime (Nat.fib k))).card : ℝ)

private theorem prime_mem_factor_list (l : List ℕ) (hprimes : ∀ q ∈ l, Nat.Prime q)
    {q : ℕ} (hq : Nat.Prime q) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons a l ih =>
    rw [List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with ha | hl
    · have h := (hprimes a (List.mem_cons_self ..)).eq_one_or_self_of_dvd q ha
      exact List.mem_cons.mpr (Or.inl (h.resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (Or.inr (ih (fun p hp => hprimes p (List.mem_cons_of_mem _ hp)) hl))

private theorem prime_from_lucas_certificate (p a : ℕ) (l : List ℕ) (hprod : l.prod = p - 1)
    (hprimes : ∀ q ∈ l, Nat.Prime q) (hfull : Nat.powMod a (p - 1) p = 1 % p)
    (hpartial : l.all (fun q => decide (Nat.powMod a ((p - 1) / q) p ≠ 1 % p)) = true) : Nat.Prime p := by
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow]
    rw [Nat.powMod_def] at hfull
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' _ 1 p).mpr hfull
  · intro q hq hd he
    have hmem := prime_mem_factor_list l hprimes hq (hprod.symm ▸ hd)
    have hnot : Nat.powMod a ((p - 1) / q) p ≠ 1 % p :=
      of_decide_eq_true (List.all_eq_true.mp hpartial q hmem)
    apply hnot
    have hh : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      simpa only [Nat.cast_pow, Nat.cast_one] using he
    rw [Nat.powMod_def]
    exact (ZMod.natCast_eq_natCast_iff' _ 1 p).mp hh

private theorem prime_f43 : Nat.Prime 433494437 := by
  apply prime_from_lucas_certificate _ 2 [2, 2, 29, 89, 199, 211] (by decide) ?_ (by decide) (by decide)
  norm_num [List.forall_mem_cons]

private theorem prime_f47 : Nat.Prime 2971215073 := by
  apply prime_from_lucas_certificate _ 5 [2, 2, 2, 2, 2, 3, 3, 7, 23, 139, 461]
    (by decide) ?_ (by decide) (by decide)
  norm_num [List.forall_mem_cons]

private theorem prime_factor_f83 : Nat.Prime 370248451 := by
  apply prime_from_lucas_certificate _ 3 [2, 3, 5, 5, 11, 13, 41, 421]
    (by decide) ?_ (by decide) (by decide)
  norm_num [List.forall_mem_cons]

set_option maxRecDepth 2048 in
private theorem prime_f83 : Nat.Prime 99194853094755497 := by
  apply prime_from_lucas_certificate _ 3 [2, 2, 2, 13, 29, 211, 421, 370248451]
    (by decide) ?_ (by decide) (by decide)
  simp only [List.forall_mem_cons, List.forall_mem_nil, prime_factor_f83, and_true]
  norm_num

theorem target_bound : FibonacciPrimeIndicesLe100CountBound (12) := by
  let S : Finset ℕ := {3, 4, 5, 7, 11, 13, 17, 23, 29, 43, 47, 83}
  have hS : S ⊆ (Finset.Icc 1 100).filter (fun k => Nat.Prime (Nat.fib k)) := by
    intro k hk
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
    apply Finset.mem_filter.mpr
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨by decide, ?_⟩
    all_goals rw [Nat.fib_eq_fastFib]
    · change Nat.Prime 2; norm_num
    · change Nat.Prime 3; norm_num
    · change Nat.Prime 5; norm_num
    · change Nat.Prime 13; norm_num
    · change Nat.Prime 89; norm_num
    · change Nat.Prime 233; norm_num
    · change Nat.Prime 1597; norm_num
    · change Nat.Prime 28657; norm_num
    · change Nat.Prime 514229; norm_num
    · exact prime_f43
    · exact prime_f47
    · exact prime_f83
  have hcard : S.card = 12 := by decide
  have hle := Finset.card_le_card hS
  rw [hcard] at hle
  change (12 : ℝ) ≤ (((Finset.Icc 1 100).filter (fun k => Nat.Prime (Nat.fib k))).card : ℝ)
  exact_mod_cast hle

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
