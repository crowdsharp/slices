import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.BigOperators

/- @donor: finite-ternary-dirichlet-prefix | Computes finite real Dirichlet sums of the ternary divisor function with symbolic exponent and cutoff. -/
section CrowdSharpDonor
namespace CrowdSharpPiltz
open scoped BigOperators

private theorem intervalSum {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    (∑ i ∈ Finset.Icc 1 n, f i) = ((List.range' 1 n).map f).sum := by
  rw [Nat.Icc_eq_range']
  simp

private def pairCount (n : ℕ) : ℕ :=
  ((List.range' 1 n).map (fun a =>
    ((List.range' 1 n).map (fun b => if n%(a*b)=0 then 1 else 0)).sum)).sum

private theorem pair_card (n : ℕ) :
    (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun ab => n%(ab.1*ab.2)=0)).card) =
      pairCount n := by
  have hs (s : Finset (ℕ × ℕ)) : (∑ _ ∈ s, (1:ℕ)) = s.card := by simp
  rw [← hs,Finset.sum_filter,Finset.sum_product,intervalSum]
  unfold pairCount
  simp_rw [intervalSum]

def weightedPrefix (exponent N : ℕ) : ℚ :=
  ((List.range' 1 N).map (fun n => (pairCount n : ℚ)/((n^exponent:ℕ):ℚ))).sum

private theorem weighted_eq (exponent N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N,
      (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun ab => n%(ab.1*ab.2)=0)).card:ℝ) /
        ((n^exponent:ℕ):ℝ)) = (weightedPrefix exponent N:ℝ) := by
  unfold weightedPrefix
  rw [← intervalSum,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [pair_card]
  simp only [Rat.cast_div,Rat.cast_natCast]

example : weightedPrefix 2 1 = 1 := by decide +kernel

end CrowdSharpPiltz
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/pi/b46-piltz-d3-zeta2-cubed-prefix-n60/ (exclude .lake/) -/



namespace SharpBounds

/-- Ternary Divisor Dirichlet Series Prefix ∑_{n=1}^{60} d₃(n) / n² ≥ C (Approaching ζ(2)³ = π⁶ / 216) (`sum_{n=1}^{60} d_3(n) / n^2 >= C  (4 -> sharp 4.0660589...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.Icc 1 60).sum (fun n => (((((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun ab => n % (ab.1 * ab.2) = 0)).card) : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ)))

set_option maxRecDepth 4096 in
private theorem exact_prefix : CrowdSharpPiltz.weightedPrefix 2 60 = (381843197087940178117951087602577156765356284703037/93909902260561420293168250843502204192353203840000:ℚ) := by
  decide +kernel

theorem target_bound : target_pred (381843197087940178117951087602577156765356284703037/93909902260561420293168250843502204192353203840000) := by
  unfold target_pred
  rw [CrowdSharpPiltz.weighted_eq, exact_prefix]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
