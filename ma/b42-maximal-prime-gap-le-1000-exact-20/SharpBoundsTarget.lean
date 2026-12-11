import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/- @donor: bounded-prime-gap-witness-search | Checks a bounded interval for a certified prime and transfers the witness to a consecutive-prime gap. -/
namespace FinitePrimeGap

def trialPrime (r p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < r * r) &&
    (List.range (min r p)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))

theorem trialPrime_sound {r p : ℕ} (h : trialPrime r p = true) : Nat.Prime p := by
  obtain ⟨hp, hd⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hmin, hmax⟩ := of_decide_eq_true hp
  refine Nat.prime_def_le_sqrt.mpr ⟨hmin, ?_⟩
  intro d hd₂ hdp hdiv
  have hsmall : d < min r p := lt_min
    (lt_of_le_of_lt hdp (Nat.sqrt_lt.mpr hmax))
    (lt_of_le_of_lt hdp (Nat.sqrt_lt_self (by omega)))
  have ht := List.all_eq_true.mp hd d (List.mem_range.mpr hsmall)
  rcases of_decide_eq_true ht with hsmall | hmod
  · exact (Nat.not_lt_of_ge hd₂) hsmall
  · exact hmod (Nat.mod_eq_zero_of_dvd hdiv)

def search (r p width : ℕ) : Bool :=
  (List.range' (p + 1) width).any (trialPrime r)

theorem gap_le_of_search {r p q width : ℕ} (h : search r p width = true)
    (hgap : ∀ t : ℕ, p < t → t < q → ¬ Nat.Prime t) : q - p ≤ width := by
  obtain ⟨t, ht, hprime⟩ := List.any_eq_true.mp h
  obtain ⟨hlo, hhi⟩ := List.mem_range'_1.mp ht
  have hq : q ≤ t := le_of_not_gt fun hlt =>
    hgap t (by omega) hlt (trialPrime_sound hprime)
  omega

theorem for_every_start {lo hi : ℕ} {f : ℕ → Bool}
    (hcheck : (List.range' lo (hi + 1 - lo)).all f = true)
    {p : ℕ} (hlo : lo ≤ p) (hhi : p ≤ hi) : f p = true :=
  List.all_eq_true.mp hcheck p (List.mem_range'_1.mpr ⟨hlo, by omega⟩)

example : 127 - 113 ≤ 14 :=
  gap_le_of_search (r := 16) (p := 113) (q := 127) rfl (by
    intro t hlo hhi
    interval_cases t <;> norm_num)

end FinitePrimeGap
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ma/b42-maximal-prime-gap-le-1000-exact-20/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximal Prime Gap G(1000) = max_{p < q ≤ 1000 Consecutive Primes} (q − p) ≤ C (`max{q - p : 2 <= p < q <= 1000, Prime(p), Prime(q), no prime in (p, q)} <= C  (24 -> sharp 20)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p ∈ Finset.Icc 2 1000, ∀ q ∈ Finset.Icc 2 1000, p < q → Nat.Prime p → Nat.Prime q → (∀ m ∈ Finset.Icc (p + 1) (q - 1), ¬ Nat.Prime m) → ((q - p : ℕ) : ℝ) ≤ C

set_option maxRecDepth 4096 in
private theorem searchAt2 :
    (List.range' 2 (66 + 1 - 2)).all (fun p => FinitePrimeGap.search 32 p (20)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt67 :
    (List.range' 67 (131 + 1 - 67)).all (fun p => FinitePrimeGap.search 32 p (20)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt132 :
    (List.range' 132 (196 + 1 - 132)).all (fun p => FinitePrimeGap.search 32 p (20)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt197 :
    (List.range' 197 (261 + 1 - 197)).all (fun p => FinitePrimeGap.search 32 p (20)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt262 :
    (List.range' 262 (326 + 1 - 262)).all (fun p => FinitePrimeGap.search 32 p (20)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt327 :
    (List.range' 327 (391 + 1 - 327)).all (fun p => FinitePrimeGap.search 32 p (20)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt392 :
    (List.range' 392 (456 + 1 - 392)).all (fun p => FinitePrimeGap.search 32 p (20)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt457 :
    (List.range' 457 (521 + 1 - 457)).all (fun p => FinitePrimeGap.search 32 p (20)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt522 :
    (List.range' 522 (586 + 1 - 522)).all (fun p => FinitePrimeGap.search 32 p (20)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt587 :
    (List.range' 587 (651 + 1 - 587)).all (fun p => FinitePrimeGap.search 32 p (20)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt652 :
    (List.range' 652 (716 + 1 - 652)).all (fun p => FinitePrimeGap.search 32 p (20)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt717 :
    (List.range' 717 (781 + 1 - 717)).all (fun p => FinitePrimeGap.search 32 p (20)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt782 :
    (List.range' 782 (846 + 1 - 782)).all (fun p => FinitePrimeGap.search 32 p (20)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt847 :
    (List.range' 847 (911 + 1 - 847)).all (fun p => FinitePrimeGap.search 32 p (20)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt912 :
    (List.range' 912 (976 + 1 - 912)).all (fun p => FinitePrimeGap.search 32 p (20)) = true := rfl

set_option maxRecDepth 4096 in
private theorem searchAt977 :
    (List.range' 977 (1000 + 1 - 977)).all (fun p => FinitePrimeGap.search 32 p (20)) = true := rfl

private theorem allStarts (p : ℕ) (hlo : 2 ≤ p) (hhi : p ≤ 1000) :
    FinitePrimeGap.search 32 p (20) = true := by
  by_cases h66 : p ≤ 66
  · exact FinitePrimeGap.for_every_start searchAt2 (by omega) h66
  by_cases h131 : p ≤ 131
  · exact FinitePrimeGap.for_every_start searchAt67 (by omega) h131
  by_cases h196 : p ≤ 196
  · exact FinitePrimeGap.for_every_start searchAt132 (by omega) h196
  by_cases h261 : p ≤ 261
  · exact FinitePrimeGap.for_every_start searchAt197 (by omega) h261
  by_cases h326 : p ≤ 326
  · exact FinitePrimeGap.for_every_start searchAt262 (by omega) h326
  by_cases h391 : p ≤ 391
  · exact FinitePrimeGap.for_every_start searchAt327 (by omega) h391
  by_cases h456 : p ≤ 456
  · exact FinitePrimeGap.for_every_start searchAt392 (by omega) h456
  by_cases h521 : p ≤ 521
  · exact FinitePrimeGap.for_every_start searchAt457 (by omega) h521
  by_cases h586 : p ≤ 586
  · exact FinitePrimeGap.for_every_start searchAt522 (by omega) h586
  by_cases h651 : p ≤ 651
  · exact FinitePrimeGap.for_every_start searchAt587 (by omega) h651
  by_cases h716 : p ≤ 716
  · exact FinitePrimeGap.for_every_start searchAt652 (by omega) h716
  by_cases h781 : p ≤ 781
  · exact FinitePrimeGap.for_every_start searchAt717 (by omega) h781
  by_cases h846 : p ≤ 846
  · exact FinitePrimeGap.for_every_start searchAt782 (by omega) h846
  by_cases h911 : p ≤ 911
  · exact FinitePrimeGap.for_every_start searchAt847 (by omega) h911
  by_cases h976 : p ≤ 976
  · exact FinitePrimeGap.for_every_start searchAt912 (by omega) h976
  exact FinitePrimeGap.for_every_start searchAt977 (by omega) hhi

theorem target_bound : target_pred (20) := by
  intro p hp q hq hpq hpPrime hqPrime hnone
  obtain ⟨hpl, hph⟩ := Finset.mem_Icc.mp hp
  have hgap := FinitePrimeGap.gap_le_of_search (q := q) (allStarts p hpl hph) (by
    intro t hpt htq
    exact hnone t (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  exact_mod_cast hgap

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
