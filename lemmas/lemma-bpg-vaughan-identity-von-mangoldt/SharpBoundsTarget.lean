import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring

/- @donor: vaughan-grouped-divisor-truncation | Exact von Mangoldt convolution with arbitrary U and V and a grouped divisor tail. -/
section CrowdSharpDonor
namespace CrowdSharpVaughan

open scoped BigOperators Classical
open ArithmeticFunction

private def cutoff (f : ArithmeticFunction ℝ) (u : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k ≤ u then f k else 0, by simp only [Nat.zero_le, ite_true, ArithmeticFunction.map_zero]⟩

private theorem cutoff_apply (f : ArithmeticFunction ℝ) (u k : ℕ) :
    cutoff f u k = if k ≤ u then f k else 0 := rfl

private theorem convolution_apply (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f * g) n = ∑ d ∈ n.divisors, f d * g (n / d) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun b c => f b * g c)]

theorem identity (U V n : ℕ) (hU : 1 ≤ U) (hn : V < n) :
    vonMangoldt n =
      (∑ d ∈ n.divisors.filter (fun d => d ≤ U), (moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) -
      (∑ m ∈ n.divisors, ∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V),
        (moebius d : ℝ) * vonMangoldt (m / d)) -
      (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
        (∑ d ∈ m.divisors.filter (fun d => d ≤ U), (moebius d : ℝ)) * vonMangoldt (n / m)) := by
  let L := vonMangoldt
  let B : ArithmeticFunction ℝ := moebius
  let Z : ArithmeticFunction ℝ := zeta
  let f := cutoff B U
  let g := cutoff L V
  have hL : L * Z = log := vonMangoldt_mul_zeta
  have hB : B * Z = 1 := coe_moebius_mul_coe_zeta
  have hzeta (F : ArithmeticFunction ℝ) (m : ℕ) :
      (F * Z) m = ∑ d ∈ m.divisors, F d := coe_mul_zeta_apply
  have hsub (F G : ArithmeticFunction ℝ) (m : ℕ) : (F - G) m = F m - G m := rfl
  have hsmall (m : ℕ) (hm : m ≤ U) : (f * Z) m = (1 : ArithmeticFunction ℝ) m := by
    rw [← hB, hzeta, hzeta]
    apply Finset.sum_congr rfl
    intro d hd
    have hd' := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
      (Nat.mem_divisors.mp hd).1
    exact cutoff_apply B U d |>.trans (if_pos (hd'.trans hm))
  have htail (m : ℕ) : (f * Z - 1) m = if U < m then (f * Z) m else 0 := by
    rw [hsub]
    by_cases hm : U < m
    · have hm1 : m ≠ 1 := by omega
      simp only [hm, ite_true, one_apply_ne hm1, sub_zero]
    · simp only [hm, ite_false, hsmall m (Nat.le_of_not_gt hm), sub_self]
  have heq : f * log - (f * g) * Z - (f * Z - 1) * (L - g) + g = L := by
    rw [← hL]
    ring
  have first (d : ℕ) : f d = if d ≤ U then (moebius d : ℝ) else 0 := cutoff_apply B U d
  have firstTerm : (f * log) n =
      ∑ d ∈ n.divisors.filter (fun d => d ≤ U), (moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
    rw [convolution_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ≤ U <;> simp only [first, log_apply, hd, ite_true, ite_false, zero_mul]
  have secondTerm (m : ℕ) : (f * g) m =
      ∑ d ∈ m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V),
        (moebius d : ℝ) * L (m / d) := by
    rw [convolution_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hd : d ≤ U <;> by_cases hq : m / d ≤ V <;>
      simp only [first, g, cutoff_apply, hd, hq, ite_true, ite_false, true_and, false_and, zero_mul, mul_zero]
  have thirdTerm : ((f * Z - 1) * (L - g)) n =
      ∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
        (∑ d ∈ m.divisors.filter (fun d => d ≤ U), (moebius d : ℝ)) * L (n / m) := by
    rw [convolution_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    have htrunc : (f * Z) m = ∑ d ∈ m.divisors.filter (fun d => d ≤ U), (moebius d : ℝ) := by
      rw [hzeta, Finset.sum_filter]
      exact Finset.sum_congr rfl fun d _ => first d
    by_cases hm : U < m <;> by_cases hq : n / m ≤ V <;>
      simp only [htail, htrunc, hsub, g, cutoff_apply, hm, hq, ← Nat.not_le,
        ite_true, ite_false, not_true_eq_false, not_false_eq_true, true_and, false_and,
        sub_self, sub_zero, zero_mul, mul_zero]
  have hg : g n = 0 := (cutoff_apply L V n).trans (if_neg hn.not_ge)
  have h := congrArg (fun F : ArithmeticFunction ℝ => F n) heq
  change (_ + g) n = L n at h
  simp only [add_apply, hsub, firstTerm, hzeta, secondTerm, thirdTerm, hg, add_zero] at h
  exact h.symm

example : vonMangoldt 2 =
    (∑ d ∈ (2 : ℕ).divisors.filter (fun d => d ≤ 1), (moebius d : ℝ) * Real.log ((2 / d : ℕ) : ℝ)) -
    (∑ m ∈ (2 : ℕ).divisors, ∑ d ∈ m.divisors.filter (fun d => d ≤ 1 ∧ m / d ≤ 1),
       (moebius d : ℝ) * vonMangoldt (m / d)) -
    (∑ m ∈ (2 : ℕ).divisors.filter (fun m => 1 < m ∧ 1 < 2 / m),
       (∑ d ∈ m.divisors.filter (fun d => d ≤ 1), (moebius d : ℝ)) * vonMangoldt (2 / m)) :=
  identity 1 1 2 (by decide) (by decide)

end CrowdSharpVaughan
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-bpg-vaughan-identity-von-mangoldt/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bounded Prime Gaps Stepping-Stone Lemma — Vaughan's Identity Decomposing Λ(n) into Type I and Type II Bilinear Sums (`lemma-bpg-vaughan-identity-von-mangoldt`):
    Vaughan's (1977) exact combinatorial identity splitting the von Mangoldt function Λ(n) for n > V into Type I (short divisor) and Type II (bilinear) sums. -/
def vaughan_identity_von_mangoldt : Prop :=
  ∀ (U V n : ℕ), 1 ≤ U → 1 ≤ V → V < n →
    ArithmeticFunction.vonMangoldt n =
      ((Nat.divisors n).filter (fun d => d ≤ U)).sum (fun d => (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)) -
      ((Nat.divisors n).sum (fun m =>
        ((Nat.divisors m).filter (fun d => d ≤ U ∧ m / d ≤ V)).sum (fun d =>
          (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (m / d)))) -
      ((Nat.divisors n).filter (fun m => U < m ∧ V < n / m)).sum (fun m =>
        (((Nat.divisors m).filter (fun d => d ≤ U)).sum (fun d => (ArithmeticFunction.moebius d : ℝ))) *
          ArithmeticFunction.vonMangoldt (n / m))

theorem target_lemma : vaughan_identity_von_mangoldt := by
  intro U V n hU _ hn
  exact CrowdSharpVaughan.identity U V n hU hn

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
