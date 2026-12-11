import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ZaunerSicPovmVerifiedDimPrefixBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ZaunerSicPovmVerifiedDimPrefixBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/za/zauner-sic-povm-verified-dim-prefix/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Zauner SIC-POVM Consecutive Verified Hilbert-Dimension Prefix D (∀ 2 ≤ d ≤ C, d² Lines Exist) (`zauner-sic-povm-verified-dim-prefix`):
    Largest consecutive Hilbert dimension C for which d²-element SIC-POVMs exist for all 2 ≤ d ≤ C. -/
def ZaunerSicPovmVerifiedDimPrefixBound (C : ℝ) : Prop :=
  2 ≤ C ∧ ∀ d : ℕ, 2 ≤ d → (d : ℝ) ≤ C →
    ∃ v : Fin (d ^ 2) → Fin d → ℂ,
      (∀ i : Fin (d ^ 2), (∑ k : Fin d, ‖v i k‖ ^ 2) = 1) ∧
      (∀ i j : Fin (d ^ 2), i ≠ j →
        ‖∑ k : Fin d, (starRingEnd ℂ (v i k)) * (v j k)‖ ^ 2 = (1 : ℝ) / ((d : ℝ) + 1))

private theorem qubitSIC :
    ∃ v : Fin 4 → Fin 2 → ℂ,
      (∀ i : Fin 4, (∑ k : Fin 2, ‖v i k‖ ^ 2) = 1) ∧
      (∀ i j : Fin 4, i ≠ j →
        ‖∑ k : Fin 2, (starRingEnd ℂ (v i k)) * v j k‖ ^ 2 = (1 / 3 : ℝ)) := by
  let a := Real.sqrt (1 / 3)
  let b := Real.sqrt (2 / 3)
  let c := Real.sqrt 2
  have ha : a ^ 2 = (1 / 3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hb : b ^ 2 = (2 / 3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hc : c ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have ha4 : a ^ 4 = (1 / 9 : ℝ) := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha]; norm_num
  have hb4 : b ^ 4 = (4 / 9 : ℝ) := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hb]; norm_num
  have hc4 : c ^ 4 = (4 : ℝ) := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc]; norm_num
  have hab : a ^ 2 * b ^ 2 = (2 / 9 : ℝ) := by rw [ha, hb]; norm_num
  have hac : a ^ 2 * c ^ 2 = (2 / 3 : ℝ) := by rw [ha, hc]; norm_num
  have hbc : b ^ 2 * c ^ 2 = (4 / 3 : ℝ) := by rw [hb, hc]; norm_num
  let v : Fin 4 → Fin 2 → ℂ :=
    ![![1, 0], ![(a : ℂ), (b : ℂ)], ![(a : ℂ), ⟨-b / 2, c / 2⟩], ![(a : ℂ), ⟨-b / 2, -c / 2⟩]]
  refine ⟨v, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp [v, Fin.sum_univ_succ, Complex.sq_norm, Complex.normSq_apply] <;>
      ring_nf <;> nlinarith only [ha, hb, hc]
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact (hij rfl).elim
      | simp [v, Fin.sum_univ_succ, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
          Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
        ring_nf
        nlinarith only [ha, hb, hc, ha4, hb4, hc4, hab, hac, hbc]

private theorem hesseSIC :
    ∃ v : Fin 9 → Fin 3 → ℂ,
      (∀ i : Fin 9, (∑ k : Fin 3, ‖v i k‖ ^ 2) = 1) ∧
      (∀ i j : Fin 9, i ≠ j →
        ‖∑ k : Fin 3, (starRingEnd ℂ (v i k)) * v j k‖ ^ 2 = (1 / 4 : ℝ)) := by
  let a := Real.sqrt (1 / 2)
  let b := Real.sqrt (3 / 2)
  have ha : a ^ 2 = (1 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hb : b ^ 2 = (3 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  have ha4 : a ^ 4 = (1 / 4 : ℝ) := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha]; norm_num
  have hb4 : b ^ 4 = (9 / 4 : ℝ) := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hb]; norm_num
  have hab : a ^ 2 * b ^ 2 = (3 / 4 : ℝ) := by rw [ha, hb]; norm_num
  let p : ℂ := ⟨a / 2, b / 2⟩
  let q : ℂ := ⟨a / 2, -b / 2⟩
  let v : Fin 9 → Fin 3 → ℂ :=
    ![![0, (a : ℂ), -(a : ℂ)], ![0, (a : ℂ), p], ![0, (a : ℂ), q],
      ![-(a : ℂ), 0, (a : ℂ)], ![p, 0, (a : ℂ)], ![q, 0, (a : ℂ)],
      ![(a : ℂ), -(a : ℂ), 0], ![(a : ℂ), p, 0], ![(a : ℂ), q, 0]]
  refine ⟨v, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [v, p, q, Fin.sum_univ_succ, Complex.sq_norm, Complex.normSq_apply] <;>
      ring_nf <;> nlinarith only [ha, hb]
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact (hij rfl).elim
      | simp [v, p, q, Fin.sum_univ_succ, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
          Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
        ring_nf
        try simp only [sq_abs, Complex.sq_norm, Complex.normSq_apply]
        try ring_nf
        nlinarith only [ha, hb, ha4, hb4, hab]

theorem target_bound : ZaunerSicPovmVerifiedDimPrefixBound (3) := by
  refine ⟨by norm_num, ?_⟩
  intro d hd hd3
  have hd' : d ≤ 3 := by exact_mod_cast hd3
  have hs : d = 2 ∨ d = 3 := by omega
  rcases hs with rfl | rfl
  · simpa only [Nat.reducePow, Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using qubitSIC
  · simpa only [Nat.reducePow, Nat.cast_ofNat, show (3 : ℝ) + 1 = 4 by norm_num] using hesseSIC

end SharpBounds

#print axioms SharpBounds.target_bound
