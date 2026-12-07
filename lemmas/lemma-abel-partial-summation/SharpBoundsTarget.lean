/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-abel-partial-summation/ -/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

open MeasureTheory Set

/-- Explicit Abel partial summation on [1, x] for a continuously differentiable weight `f`. -/
def abel_partial_summation_spec : Prop :=
  ∀ (a : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ),
    1 ≤ x →
    ContDiffOn ℝ 1 f (Set.Icc 1 x) →
    (∑ n ∈ Finset.Icc 1 (Nat.floor x), a n * f (n : ℝ)) =
      (∑ n ∈ Finset.Icc 1 (Nat.floor x), a n) * f x -
      ∫ t in Set.Icc (1 : ℝ) x,
        (∑ n ∈ Finset.Icc 1 (Nat.floor t), a n) * deriv f t

theorem target_lemma : abel_partial_summation_spec := by
  intro a f x hx hf
  classical
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hint : IntegrableOn (deriv f) (Set.Icc 1 x) := by
    have hc : IntegrableOn (derivWithin f (Set.Icc 1 x)) (Set.Icc 1 x) := (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hx) (by simp)).integrableOn_compact isCompact_Icc
    apply hc.congr
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  let S := Finset.Icc 1 ⌊x⌋₊
  let G (n : ℕ) := (Set.Ici (n : ℝ)).indicator (fun t => a n * deriv f t)
  have hG (n : ℕ) : IntegrableOn (G n) (Set.Icc 1 x) :=
    IntegrableOn.indicator (hint.const_mul (a n)) measurableSet_Ici
  have hstep (t : ℝ) (ht : t ∈ Set.Icc 1 x) :
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) * deriv f t = ∑ n ∈ S, G n t := by
    have hfilter : Finset.Icc 1 ⌊t⌋₊ = S.filter (fun n : ℕ => (n : ℝ) ≤ t) := by
      ext n
      simp only [S, Finset.mem_filter, Finset.mem_Icc, ← Nat.le_floor_iff (by linarith [ht.1] : 0 ≤ t)]
      have := Nat.floor_mono ht.2
      omega
    rw [hfilter, Finset.sum_mul, Finset.sum_filter]
    rfl
  have hterm (n : ℕ) (hn : n ∈ S) :
      ∫ t in Set.Icc (1 : ℝ) x, G n t = a n * (f x - f n) := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    have hl' : (1 : ℝ) ≤ n := by exact_mod_cast hl
    have hu' : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).1 hu
    have hs : Set.Icc (1 : ℝ) x ∩ Set.Ici (n : ℝ) = Set.Icc (n : ℝ) x := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hl'.trans h.1, h.2⟩, h.1⟩⟩
    simp only [G, setIntegral_indicator measurableSet_Ici, hs, integral_const_mul]
    congr 1
    have hft := intervalIntegral.integral_deriv_of_contDiffOn_Icc
      (hf.mono (Set.Icc_subset_Icc_left hl')) hu'
    rwa [intervalIntegral.integral_of_le hu', restrict_Ioc_eq_restrict_Icc] at hft
  change (∑ n ∈ S, a n * f n) = (∑ n ∈ S, a n) * f x - _
  rw [setIntegral_congr_fun measurableSet_Icc hstep, integral_finsetSum S (fun n _ => hG n),
    Finset.sum_congr rfl hterm, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun n _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
