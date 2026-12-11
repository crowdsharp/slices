/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-gauss-totient-divisor-sum-even-cap`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-gauss-totient-divisor-sum-even-cap/ (exclude .lake/) -/

import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Gauss's Totient Divisor-Sum Identity (∑_{d ∣ n} φ(d) = n) & Sharp Even-Integer Ratio φ(2m) ≤ m (`summit-gauss-totient-divisor-sum-even-cap`):
    Partitioning {1, …, n} by gcd(k, n) = n / d yields Gauss's identity ∑_{d ∣ n} φ(d) = n for all n ∈ ℕ, while restricting coprime residues mod 2m to odd integers proves φ(2m) ≤ m (ratio ≤ 1/2, sharp on every power of two 2^k)!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-gauss-totient-divisor-sum-even-cap/`. -/
def target_conjecture : Prop :=
  (∀ n : ℕ, ∑ d ∈ n.divisors, Nat.totient d = n) ∧
  (∀ m : ℕ, 1 ≤ m → Nat.totient (2 * m) ≤ m)

private theorem odd_count (m : ℕ) :
    ((Finset.range (2*m)).filter (fun k => k%2=1)).card = m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2*(m+1)=2*m+1+1 by omega, Finset.range_add_one, Finset.range_add_one]
      rw [Finset.filter_insert, Finset.filter_insert]
      have ho : (2*m+1)%2=1 := by omega
      have he : ¬ (2*m)%2=1 := by omega
      rw [if_pos ho, if_neg he, Finset.card_insert_of_notMem]
      · rw [ih]
      · simp

private theorem even_totient (m : ℕ) : Nat.totient (2*m) ≤ m := by
  rw [Nat.totient_eq_card_coprime]
  calc
    _ ≤ ((Finset.range (2*m)).filter (fun k => k%2=1)).card := by
      refine Finset.card_le_card (fun j hj => ?_)
      obtain ⟨hmem, hc⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      by_contra! hn
      have hd : 2 ∣ j := by omega
      have hg : 2 ∣ Nat.gcd (2*m) j := Nat.dvd_gcd (dvd_mul_right 2 m) hd
      change Nat.gcd (2*m) j = 1 at hc
      rw [hc] at hg
      omega
    _ = m := odd_count m

theorem target_theorem : target_conjecture := by
  exact ⟨Nat.sum_totient, fun m _ => even_totient m⟩

end SharpBounds

#print axioms SharpBounds.target_theorem
