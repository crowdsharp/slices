import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_sic_povm_gerzon_d2_upper_and_qubit_witness/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Complex Gerzon N ≤ d² Equiangular Upper Bound & Exact Qubit (d = 2) Tetrahedral 4-Line SIC-POVM (`lemma-sic-povm-gerzon-d2-upper-and-qubit-witness`): Proves both the universal N ≤ d² upper bound on equiangular lines in ℂ^d (via linear independence of rank-1 projectors P_i in Herm(ℂ^d) ≅ ℝ^{d²}) and the exact d = 2 tetrahedral 4-line witness. -/
def lemma_sic_povm_gerzon_d2_upper_and_qubit_witness_spec : Prop :=
  (∀ (d N : ℕ) (α : ℝ) (v : Fin N → Fin d → ℂ),
    1 ≤ d → 0 ≤ α → α < 1 →
    (∀ i : Fin N, (∑ k : Fin d, ‖v i k‖ ^ 2) = 1) →
    (∀ i j : Fin N, i ≠ j →
      ‖∑ k : Fin d, (starRingEnd ℂ (v i k)) * (v j k)‖ ^ 2 = α) →
    N ≤ d ^ 2) ∧
  (∃ v : Fin 4 → Fin 2 → ℂ,
    (∀ i : Fin 4, (∑ k : Fin 2, ‖v i k‖ ^ 2) = 1) ∧
    (∀ i j : Fin 4, i ≠ j →
      ‖∑ k : Fin 2, (starRingEnd ℂ (v i k)) * (v j k)‖ ^ 2 = (1 / 3 : ℝ)))

private theorem complexGerzon (d N : ℕ) (α : ℝ) (v : Fin N → Fin d → ℂ)
    (hα : α < 1)
    (hunit : ∀ i : Fin N, (∑ k : Fin d, ‖v i k‖ ^ 2) = 1)
    (hequi : ∀ i j : Fin N, i ≠ j →
      ‖∑ k : Fin d, (starRingEnd ℂ (v i k)) * (v j k)‖ ^ 2 = α) :
    N ≤ d ^ 2 := by
  classical
  let P (i : Fin N) (e : Fin d × Fin d) := (starRingEnd ℂ (v i e.1)) * v i e.2
  let I (i j : Fin N) := ∑ k : Fin d, (starRingEnd ℂ (v i k)) * v j k
  let B (j : Fin N) (Q : Fin d × Fin d → ℂ) :=
    ∑ k : Fin d, ∑ l : Fin d, Q (k,l) * (v j k * (starRingEnd ℂ (v j l)))
  have hunitC (i : Fin N) : I i i = 1 := by
    change (∑ k : Fin d, (starRingEnd ℂ (v i k)) * v i k) = 1
    simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum]
    rw [hunit i, Complex.ofReal_one]
  have htrace (i : Fin N) : (∑ k : Fin d, P i (k,k)) = 1 := hunitC i
  have hgram (j i : Fin N) : B j (P i) = if i = j then 1 else (α : ℂ) := by
    have hstar : (starRingEnd ℂ (I i j)) = ∑ k : Fin d, v i k * (starRingEnd ℂ (v j k)) := by
      simp only [I, map_sum, map_mul, starRingEnd_apply, star_star]
    have hpair : B j (P i) = I i j * (starRingEnd ℂ (I i j)) := by
      rw [hstar]
      dsimp only [B, P, I]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [hpair, Complex.mul_conj', ← Complex.ofReal_pow]
    by_cases hij : i = j
    · subst i
      rw [hunitC j]
      norm_num
    · rw [ite_eq_right hij]
      exact congrArg Complex.ofReal (hequi i j hij)
  have hLi : LinearIndependent ℂ P := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have hcoord (e : Fin d × Fin d) : (∑ i : Fin N, c i * P i e) = 0 := by
      have h := congrFun hc e
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    have hsum : (∑ i : Fin N, c i) = 0 := calc
      _ = ∑ i : Fin N, c i * (∑ k : Fin d, P i (k,k)) := by simp only [htrace, mul_one]
      _ = ∑ k : Fin d, ∑ i : Fin N, c i * P i (k,k) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero (fun k _ => hcoord (k,k))
    have hweight : (∑ i : Fin N, c i * (if i = j then 1 else (α : ℂ))) = 0 := calc
      _ = ∑ i : Fin N, c i * B j (P i) := by simp only [hgram]
      _ = ∑ k : Fin d, ∑ l : Fin d, (∑ i : Fin N, c i * P i (k,l)) *
          (v j k * (starRingEnd ℂ (v j l))) := by
        simp only [B, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = 0 := by simp only [hcoord, zero_mul, Finset.sum_const_zero]
    have hoff : (∑ i ∈ Finset.univ.erase j, c i) = -c j := by
      apply eq_neg_of_add_eq_zero_left
      rw [Finset.sum_erase_add Finset.univ c (Finset.mem_univ j), hsum]
    have hw := Finset.sum_erase_add Finset.univ (fun i : Fin N => c i * (if i = j then 1 else (α : ℂ)))
      (Finset.mem_univ j)
    rw [hweight, ite_eq_left rfl, mul_one] at hw
    have hpart : (∑ i ∈ Finset.univ.erase j, c i * (if i = j then 1 else (α : ℂ))) =
        (α : ℂ) * (∑ i ∈ Finset.univ.erase j, c i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl
        (fun i hi => by rw [ite_eq_right (Finset.mem_erase.mp hi).1, mul_comm])
    have hz : ((1 : ℂ) - α) * c j = 0 := calc
      _ = (α : ℂ) * (-c j) + c j := by ring
      _ = 0 := by simpa only [hpart, hoff] using hw
    have hαC : (1 : ℂ) - α ≠ 0 := by
      exact_mod_cast (sub_ne_zero.mpr (ne_of_gt hα) : (1 : ℝ) - α ≠ 0)
    exact (mul_eq_zero.mp hz).resolve_left hαC
  have hd := hLi.fintype_card_le_finrank
  simpa only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, pow_two] using hd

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

theorem target_lemma : lemma_sic_povm_gerzon_d2_upper_and_qubit_witness_spec := by
  refine ⟨?_, qubitSIC⟩
  intro d N α v _ _ hα hunit hequi
  exact complexGerzon d N α v hα hunit hequi

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
