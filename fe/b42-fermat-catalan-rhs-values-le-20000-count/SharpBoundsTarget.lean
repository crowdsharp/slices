import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fe/b42-fermat-catalan-rhs-values-le-20000-count/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Distinct Hyperbolic Fermat–Catalan Values #{c^r ≤ 20000 : Coprime a^p+b^q=c^r, a,b,c≥2, 1/p+1/q+1/r < 1} ≥ C (`|{N <= 20000 : exists a,b,c>=2, p,q,r>=2, gcd(a,b)=1, 1/p+1/q+1/r < 1, a^p+b^q=c^r=N}| >= C  (3 -> 4)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 2 20000).filter (fun N => ∃ a ∈ Finset.Icc 2 142, ∃ b ∈ Finset.Icc 2 142, ∃ c ∈ Finset.Icc 2 142, ∃ p ∈ Finset.Icc 2 14, ∃ q ∈ Finset.Icc 2 14, ∃ r ∈ Finset.Icc 2 14, Nat.Coprime a b ∧ q * r + p * r + p * q < p * q * r ∧ a ^ p + b ^ q = N ∧ c ^ r = N)).card : ℕ) : ℝ)

theorem target_bound : target_pred (4) := by
  classical
  let W : Finset ℕ := {81, 5041, 14884, 512}
  have hc : W.card = 4 := by decide
  refine (show (4:ℝ) ≤ (W.card:ℝ) by rw [hc]; norm_num).trans ?_
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  simp only [W, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩
    exact ⟨2, by decide, 7, by decide, 3, by decide, 5, by decide, 2, by decide,
      4, by decide, by decide, by decide, by decide, by decide⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩
    exact ⟨2, by decide, 17, by decide, 71, by decide, 7, by decide, 3, by decide,
      2, by decide, by decide, by decide, by decide, by decide⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩
    exact ⟨3, by decide, 11, by decide, 122, by decide, 5, by decide, 4, by decide,
      2, by decide, by decide, by decide, by decide, by decide⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩
    exact ⟨7, by decide, 13, by decide, 2, by decide, 3, by decide, 2, by decide,
      9, by decide, by decide, by decide, by decide, by decide⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
