import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt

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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/bo/b37-bombieri-vinogradov-sum-x200-q14-upper/ (exclude .lake/) -/



open Classical

namespace SharpBounds

/-- Finite Bombieri–Vinogradov Discrepancy (1/(√200 log 200)) ∑_{q≤14} max_{(a,q)=1} |π(200;q,a) − π(200)/φ(q)| ≤ C (`(sum_{q=1}^{14} max_{(a,q)=1} |pi(200; q, a) - pi(200)/phi(q)|) / (sqrt(200) * log 200) <= C  (0.323415...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ f : ℕ → ℕ, (∀ q ∈ Finset.Icc 1 14, 1 ≤ f q ∧ f q ≤ q ∧ Nat.Coprime (f q) q) → (((Finset.Icc 1 14).sum (fun q => |((((Finset.Icc 2 200).filter (fun p => Nat.Prime p ∧ p % q = (f q) % q)).card : ℝ) - (((Finset.Icc 2 200).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ))|))) ≤ C * (Real.sqrt 200 * Real.log 200)

private def sample : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199}
set_option maxRecDepth 4096 in
private theorem sample_eq : (Finset.Icc 2 200).filter Nat.Prime = sample := by
  have hi : Finset.Icc 2 200 = Finset.Icc 2 100 ∪ Finset.Icc 101 200 := by ext; simp; omega
  rw [hi, Finset.filter_union,
    show (Finset.Icc 2 100).filter Nat.Prime = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} by decide +kernel,
    show (Finset.Icc 101 200).filter Nat.Prime = {101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} by decide +kernel]
  decide +kernel
private theorem log100_lower : (4605170185/1000000000:ℝ) ≤ Real.log 100 := by
  rw [show (100:ℝ) = 10*10 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_ten_eq]
  linarith only [Real.log_two_gt_d9, Real.log_five_gt_d9]

theorem target_bound : target_pred (32341502321/100000000000) := by
  intro f hf
  simp_rw [← Finset.filter_filter, sample_eq]
  have h := CrowdSharpProgressionErrors.selected_sum_le_envelope sample (Finset.Icc 1 14) f
    (fun q hq => by
      obtain ⟨h1, h2, h3⟩ := hf q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩)
  rw [show (∑ q ∈ Finset.Icc 1 14, CrowdSharpProgressionErrors.envelope sample q : ℚ) =
      (727/30:ℚ) by decide +kernel] at h
  push_cast at h
  have hs : (1414213562/100000000:ℝ) ≤ Real.sqrt 200 := Real.le_sqrt_of_sq_le (by norm_num)
  have hl : (5298317365/1000000000:ℝ) ≤ Real.log 200 := by
    rw [show (200:ℝ) = 2*100 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [log100_lower, Real.log_two_gt_d9]
  refine h.trans ?_
  nlinarith only [mul_le_mul hs hl (by norm_num) (Real.sqrt_nonneg _)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
