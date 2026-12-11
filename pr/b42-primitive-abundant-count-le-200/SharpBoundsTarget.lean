import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b42-primitive-abundant-count-le-200/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Count of Primitive Abundant Numbers #{2 ≤ n ≤ 200 : σ(n) > 2n ∧ ∀ d ∣ n, d < n → σ(d) ≤ 2d} ≥ C (`|{2 <= n <= 200 : sigma(n) > 2*n and forall proper d | n, sigma(d) <= 2*d}| >= C  (13 -> sharp 17)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 2 200).filter (fun n => 2 * n < ((Finset.Icc 1 n).filter (fun d => d ∣ n)).sum id ∧ ∀ d ∈ (Finset.Icc 1 (n - 1)).filter (fun d => d ∣ n), ((Finset.Icc 1 d).filter (fun e => e ∣ d)).sum id ≤ 2 * d)).card : ℕ) : ℝ)

set_option maxRecDepth 5000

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

private theorem primitive_deficient (n : ℕ)
    (h : ∀ d : Fin n, d.val ∣ n → divisorTotal d.val d.val ≤ 2*d.val) :
    ∀ d ∈ (Icc 1 (n-1)).filter (fun d => d ∣ n),
      ((Icc 1 d).filter (fun e => e ∣ d)).sum id ≤ 2*d := by
  intro d hd
  have h' : d < n := by
    obtain ⟨hd1,hdl⟩ := mem_Icc.mp (mem_filter.mp hd).1
    omega
  rw [← divisorTotal_filter]
  exact h ⟨d,h'⟩ (mem_filter.mp hd).2

theorem target_bound : target_pred (17) := by
  unfold target_pred
  have hcount : ({12,18,20,30,42,56,66,70,78,88,102,104,114,138,174,186,196}:Finset ℕ).card = 17 := by decide +kernel
  change (↑(17:ℕ):ℝ) ≤ _
  apply Nat.cast_le.mpr
  rw [← hcount]
  apply card_le_card
  intro n hn
  simp only [mem_insert,mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine mem_filter.mpr ⟨by norm_num [mem_Icc], ?_, ?_⟩
    · rw [← divisorTotal_filter]
      decide +kernel
    · exact primitive_deficient _ (by decide +kernel)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
