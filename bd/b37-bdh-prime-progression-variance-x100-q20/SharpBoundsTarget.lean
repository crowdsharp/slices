import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- @donor: finite-progression-error-rationals | Transfers rational class-count variance and absolute-error envelopes to real bounds for arbitrary finite samples and moduli. -/
section CrowdSharpDonor
namespace CrowdSharpProgressionErrors
open scoped BigOperators
open Finset

def residues (q : ℕ) : Finset ℕ :=
  (Icc 1 q).filter (fun a => Nat.Coprime a q)

def error (S : Finset ℕ) (q a : ℕ) : ℚ :=
  ((S.filter (fun n => n % q = a % q)).card : ℚ) - S.card / (Nat.totient q : ℚ)

theorem error_cast (S : Finset ℕ) (q a : ℕ) :
    (error S q a : ℝ) =
      ((S.filter (fun n => n % q = a % q)).card : ℝ) - S.card / (Nat.totient q : ℝ) := by
  unfold error
  push_cast
  rfl

theorem variance_cast (S Q : Finset ℕ) :
    (∑ q ∈ Q, ∑ a ∈ residues q,
      (((S.filter (fun n => n % q = a % q)).card : ℝ) - S.card / (Nat.totient q : ℝ)) ^ 2) =
      ((∑ q ∈ Q, ∑ a ∈ residues q, (error S q a)^2 : ℚ) : ℝ) := by
  push_cast
  simp only [error_cast]

def envelope (S : Finset ℕ) (q : ℕ) : ℚ :=
  (insert 0 ((residues q).image (fun a => |error S q a|))).max' (by simp)

theorem error_le_envelope (S : Finset ℕ) {q a : ℕ} (ha : a ∈ residues q) :
    |error S q a| ≤ envelope S q := by
  apply le_max' _ _
  exact mem_insert_of_mem (mem_image_of_mem _ ha)

theorem selected_sum_le_envelope (S Q : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ q ∈ Q, f q ∈ residues q) :
    (∑ q ∈ Q, |(((S.filter (fun n => n % q = f q % q)).card : ℝ) - S.card / (Nat.totient q : ℝ))|) ≤
      ((∑ q ∈ Q, envelope S q : ℚ) : ℝ) := by
  have h : (∑ q ∈ Q, |error S q (f q)|) ≤ ∑ q ∈ Q, envelope S q :=
    sum_le_sum fun q hq => error_le_envelope S (hf q hq)
  have hcast := (Rat.cast_le (K := ℝ)).2 h
  push_cast at hcast
  rw [Rat.cast_sum]
  simpa only [error_cast] using hcast

example : |error ({2, 3, 5} : Finset ℕ) 4 1| ≤ envelope {2, 3, 5} 4 :=
  error_le_envelope _ (by decide)

end CrowdSharpProgressionErrors
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/bd/b37-bdh-prime-progression-variance-x100-q20/ (exclude .lake/) -/



open Classical

namespace SharpBounds

/-- Normalized Barban–Davenport–Halberstam Variance (1/(100 log 100)) ∑_{q≤20} ∑_{(a,q)=1} (π(100;q,a) − π(100)/φ(q))² ≤ C (`(sum_{q=1}^{20} sum_{(a,q)=1} (pi(100; q, a) - pi(100)/phi(q))^2) / (100 * log 100) <= C  (0.185465...)`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 20).sum (fun q => (((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).sum (fun a => ((((Finset.Icc 2 100).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) - (((Finset.Icc 2 100).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)) ^ 2))))) ≤ C * (100 * Real.log 100)

private def sample : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
set_option maxRecDepth 4096 in
private theorem sample_eq : (Finset.Icc 2 100).filter Nat.Prime = sample := by
  decide +kernel
private theorem log100_lower : (4605170185/1000000000:ℝ) ≤ Real.log 100 := by
  rw [show (100:ℝ) = 10*10 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_ten_eq]
  linarith only [Real.log_two_gt_d9, Real.log_five_gt_d9]

theorem target_bound : target_pred (927324277/5000000000) := by
  unfold target_pred
  simp_rw [← Finset.filter_filter, sample_eq]
  have hv := CrowdSharpProgressionErrors.variance_cast sample (Finset.Icc 1 20)
  change (∑ q ∈ Finset.Icc 1 20, ∑ a ∈ CrowdSharpProgressionErrors.residues q, _) ≤ _
  rw [hv, show (∑ q ∈ Finset.Icc 1 20, ∑ a ∈ CrowdSharpProgressionErrors.residues q,
      (CrowdSharpProgressionErrors.error sample q a)^2 : ℚ) = (12299/144:ℚ) by decide +kernel]
  push_cast
  linarith only [log100_lower]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
