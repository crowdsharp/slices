import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field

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

/- Benoist, Equiangle, Lemma 9.19. The displayed coordinates use an
   orthogonal basis whose four vectors have the same squared norm. -/
private def sic4Raw (x : ℝ) : Fin 16 → Fin 4 → ℂ :=
  ![![(x : ℂ),1,1,1], ![(x : ℂ),1,-1,-1],
    ![(x : ℂ),-1,1,-1], ![(x : ℂ),-1,-1,1],
    ![Complex.I,(x : ℂ),1,-Complex.I], ![-Complex.I,(x : ℂ),1,Complex.I],
    ![Complex.I,(x : ℂ),-1,Complex.I], ![-Complex.I,(x : ℂ),-1,-Complex.I],
    ![Complex.I,-Complex.I,(x : ℂ),1], ![-Complex.I,Complex.I,(x : ℂ),1],
    ![Complex.I,Complex.I,(x : ℂ),-1], ![-Complex.I,-Complex.I,(x : ℂ),-1],
    ![Complex.I,1,-Complex.I,(x : ℂ)], ![-Complex.I,1,Complex.I,(x : ℂ)],
    ![Complex.I,-1,Complex.I,(x : ℂ)], ![-Complex.I,-1,-Complex.I,(x : ℂ)]]

private theorem sic4Raw_unit (x : ℝ) (i : Fin 16) :
    (∑ k : Fin 4, ‖sic4Raw x i k‖ ^ 2) = x^2+3 := by
  fin_cases i <;>
    simp [sic4Raw, Fin.sum_univ_succ, Complex.sq_norm, Complex.normSq_apply] <;> ring

set_option maxHeartbeats 1600000 in
private theorem sic4Raw_pair (x : ℝ) (hx : x^4 = 4*x^2+1)
    (i j : Fin 16) (hij : i ≠ j) :
    ‖∑ k : Fin 4, (starRingEnd ℂ (sic4Raw x i k)) * sic4Raw x j k‖ ^ 2 =
      (x^2+3)^2 / 5 := by
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact (hij rfl).elim
    | simp [sic4Raw, Fin.sum_univ_succ, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im]
      ring_nf
      nlinarith only [hx]

private theorem sic4 :
    ∃ v : Fin 16 → Fin 4 → ℂ,
      (∀ i : Fin 16, (∑ k : Fin 4, ‖v i k‖ ^ 2) = 1) ∧
      (∀ i j : Fin 16, i ≠ j →
        ‖∑ k : Fin 4, (starRingEnd ℂ (v i k)) * v j k‖ ^ 2 = (1 / 5 : ℝ)) := by
  let x := Real.sqrt (Real.sqrt 5 + 2)
  let s := Real.sqrt (x^2+3)
  have hx2 : x^2 = Real.sqrt 5 + 2 := Real.sq_sqrt (by positivity)
  have hx4 : x^4 = 4*x^2+1 := by
    rw [show x^4 = (x^2)^2 by ring, hx2]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hx3 : 0 < x^2+3 := by positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hx3
  have hs2 : s^2 = x^2+3 := Real.sq_sqrt hx3.le
  let v (i : Fin 16) (k : Fin 4) : ℂ := sic4Raw x i k / (s : ℂ)
  refine ⟨v, ?_, ?_⟩
  · intro i
    simp only [v, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    rw [← Finset.sum_div, sic4Raw_unit, hs2, div_self hx3.ne']
  · intro i j hij
    have he :
        (∑ k : Fin 4, (starRingEnd ℂ (v i k)) * v j k) =
          (∑ k : Fin 4, (starRingEnd ℂ (sic4Raw x i k)) * sic4Raw x j k) / (s : ℂ)^2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      simp [v, map_div₀, Complex.conj_ofReal, div_mul_div_comm, pow_two]
    rw [he, norm_div, norm_pow, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      sic4Raw_pair x hx4 i j hij, hs2]
    field_simp

theorem target_bound : ZaunerSicPovmVerifiedDimPrefixBound (4 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro d hd hd4
  have hd' : d ≤ 4 := by exact_mod_cast hd4
  have hs : d = 2 ∨ d = 3 ∨ d = 4 := by omega
  rcases hs with rfl | rfl | rfl
  · simpa only [Nat.reducePow, Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using qubitSIC
  · simpa only [Nat.reducePow, Nat.cast_ofNat, show (3 : ℝ) + 1 = 4 by norm_num] using hesseSIC
  · simpa only [Nat.reducePow, Nat.cast_ofNat, show (4 : ℝ) + 1 = 5 by norm_num] using sic4

end SharpBounds

#print axioms SharpBounds.target_bound
