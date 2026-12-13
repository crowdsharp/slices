import OddPerfectDag.Specs
import Mathlib.Data.Nat.Sqrt

open OddPerfectDag.Specs

namespace OddPerfectDag.OddPrefixShard10000

private def contribution (n d : ℕ) : ℕ :=
  if 0 < d ∧ n % d = 0 ∧ d ≤ n / d then
    d + (if d < n / d then n / d else 0)
  else 0

private def pairedSum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => pairedSum n d + contribution n d

private theorem pairedSum_eq (n m : ℕ) :
    pairedSum n m = ∑ d ∈ Finset.range m, contribution n d := by
  induction m with
  | zero => simp [pairedSum]
  | succ m ih => rw [pairedSum, Finset.sum_range_succ, ih]

private theorem divisors_sum_eq (n : ℕ) (hn : 0 < n) (hmax : n ≤ 10000) :
    n.divisors.sum id = pairedSum n 101 := by
  classical
  let small := n.divisors.filter (fun d => d ≤ n / d)
  let strict := n.divisors.filter (fun d => d < n / d)
  let large := n.divisors.filter (fun d => n / d < d)
  have hsplit : (∑ d ∈ small, d) + (∑ d ∈ large, d) = n.divisors.sum id := by
    simpa only [small, large, not_le, id_eq] using
      (Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ n / d) id)
  have hfun (d : ℕ) (hd : d ∈ n.divisors) :
      n / d ∈ n.divisors ∧ n / (n / d) = d := by
    have hdvd := Nat.dvd_of_mem_divisors hd
    exact ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hn.ne'⟩,
      Nat.div_div_self hdvd hn.ne'⟩
  have hflip : (∑ d ∈ strict, n / d) = ∑ d ∈ large, d := by
    refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hm, hh⟩ := Finset.mem_filter.mp hd
      obtain ⟨hm', hi⟩ := hfun d hm
      exact Finset.mem_filter.mpr ⟨hm', by simpa only [hi] using hh⟩
    · intro a ha b hb heq
      have ha' := (hfun a (Finset.mem_filter.mp ha).1).2
      have hb' := (hfun b (Finset.mem_filter.mp hb).1).2
      rw [heq, hb'] at ha'
      exact ha'.symm
    · intro d hd
      obtain ⟨hm, hh⟩ := Finset.mem_filter.mp hd
      obtain ⟨hm', hi⟩ := hfun d hm
      exact ⟨n / d, Finset.mem_filter.mpr ⟨hm', by simpa only [hi] using hh⟩, hi⟩
    · intro d _
      rfl
  have hcond : (Finset.range 101).filter (fun d => 0 < d ∧ n % d = 0 ∧ d ≤ n / d) = small := by
    ext d
    simp only [small, Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · intro h
      exact ⟨⟨Nat.dvd_of_mod_eq_zero h.2.2.1, hn.ne'⟩, h.2.2.2⟩
    · intro ⟨⟨hdvd, _⟩, hle⟩
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
      have hsq : d * d ≤ n := by
        calc
          _ ≤ (n / d) * d := Nat.mul_le_mul_right _ hle
          _ = _ := Nat.div_mul_cancel hdvd
      have hroot : n.sqrt < 101 := Nat.sqrt_lt.mpr (by omega)
      exact ⟨((Nat.le_sqrt).mpr hsq).trans_lt hroot, hpos, Nat.mod_eq_zero_of_dvd hdvd, hle⟩
  have hstrict : small.filter (fun d => d < n / d) = strict := by
    ext d
    simp only [strict, small, Finset.mem_filter]
    exact ⟨fun ⟨⟨h, _⟩, hlt⟩ => ⟨h, hlt⟩,
      fun ⟨h, hlt⟩ => ⟨⟨h, hlt.le⟩, hlt⟩⟩
  rw [pairedSum_eq, ← hsplit, ← hflip, ← hstrict]
  simp only [contribution, ← Finset.sum_filter, hcond, Finset.sum_add_distrib]

private def verifyOdd : ℕ → Bool
  | 0 => true
  | a + 1 =>
      let n := 2 * a + 1
      decide (pairedSum n 101 ≠ 2 * n) && verifyOdd a

private theorem verifyOdd_sound (a b : ℕ) (h : verifyOdd a = true) (hb : b < a) :
    pairedSum (2 * b + 1) 101 ≠ 2 * (2 * b + 1) := by
  induction a with
  | zero => omega
  | succ a ih =>
    simp only [verifyOdd, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases heq : b = a
    · simpa only [heq] using h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 32000000 in
private theorem table_verified : verifyOdd 5000 = true := rfl

theorem odd_prefix_shard10000_ok : OddPrefixShard10000Spec := by
  intro n hn hmax hPerfect
  have hPair := divisors_sum_eq n hn hmax
  have hOdd := hPerfect.2.1
  have hcalc := verifyOdd_sound 5000 (n / 2) table_verified (by omega)
  have heq : 2 * (n / 2) + 1 = n := by omega
  rw [heq, ← hPair] at hcalc
  exact hcalc hPerfect.2.2

#print axioms odd_prefix_shard10000_ok

end OddPerfectDag.OddPrefixShard10000
