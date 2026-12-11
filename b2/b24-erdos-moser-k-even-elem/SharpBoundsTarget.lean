import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24ErdosMoserKEvenElemBound (D : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24ErdosMoserKEvenElemBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/b24-erdos-moser-k-even-elem/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: any non-trivial solution to the Erdős–Moser equation
    `∑_{j=1}^{m-1} j^k = m^k` with `m > 3` and `k ≥ 1` has `2 ∣ k` (`D = 2`). -/
def B24ErdosMoserKEvenElemBound (D : ℝ) : Prop :=
  D = 2 ∧ ∀ m k : ℕ, 3 < m → 1 ≤ k → (∑ j ∈ Finset.Ico 1 m, j ^ k) = m ^ k → 2 ∣ k

private theorem sum_ico_from_one {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (h : f 0 = 0) (m : ℕ) :
    (∑ j ∈ Finset.Ico 1 m, f j) = ∑ j ∈ Finset.range m, f j := by
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  · intro j hj hn
    have hj' := Finset.mem_range.mp hj
    have hz : j = 0 := by
      by_contra hne
      exact hn (Finset.mem_Ico.mpr ⟨by omega, hj'⟩)
    simpa only [hz] using h

private theorem erdos_moser_even (m k : ℕ) (hm : 3 < m) (hk : 1 ≤ k)
    (h : (∑ j ∈ Finset.range m, j ^ k) = m^k) : 2 ∣ k := by
  by_contra hne
  have ho : Odd k := Nat.odd_iff.mpr (by omega)
  let R := ZMod (m - 1)
  have hs0 := congrArg (fun a : ℕ => (a : R)) h
  push_cast at hs0
  have hz : ((m - 1 : ℕ) : R) = 0 := ZMod.natCast_self _
  have hm1 : (m : R) = 1 := by
    have he : (m - 1) + 1 = m := by omega
    have hh := congrArg (fun a : ℕ => (a : R)) he
    push_cast at hh
    rw [hz, zero_add] at hh
    exact hh.symm
  have hs : (∑ j ∈ Finset.range m, (j : R)^k) = 1 := by
    simpa only [hm1, one_pow] using hs0
  have href : (∑ j ∈ Finset.range m, ((m - 1 - j : ℕ) : R)^k) =
      ∑ j ∈ Finset.range m, (j : R)^k :=
    Finset.sum_range_reflect (fun j : ℕ => (j : R)^k) m
  have hh : (∑ j ∈ Finset.range m, ((m - 1 - j : ℕ) : R)^k) =
      ∑ j ∈ Finset.range m, -((j : R)^k) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have he : ((m-1-j : ℕ) : R) = -(j : R) := by
      rw [Nat.cast_sub (show j ≤ m-1 by omega), hz, zero_sub]
    rw [he, ho.neg_pow]
  rw [hh, Finset.sum_neg_distrib, hs] at href
  have hd := ZMod.neg_one_eq_one_iff.mp href
  omega

theorem target_bound : B24ErdosMoserKEvenElemBound (2) := by
  refine ⟨rfl, ?_⟩
  intro m k hm hk h
  rw [sum_ico_from_one (fun j : ℕ => j ^ k) (zero_pow (by omega))] at h
  exact erdos_moser_even m k hm hk h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
