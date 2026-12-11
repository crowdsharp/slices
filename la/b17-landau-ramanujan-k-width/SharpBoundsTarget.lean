import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B17LandauRamanujanKWidthBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B17LandauRamanujanKWidthBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under la/b17-landau-ramanujan-k-width/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Landau–Ramanujan constant `K` lies in `[a, b]` with `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B17LandauRamanujanKWidthBound (W : ℝ) : Prop :=
  ∃ (K : ℝ) (lo hi : ℚ),
    Filter.Tendsto
      (fun N : ℕ =>
        (Real.sqrt 2)⁻¹ *
          ∏ p ∈ (Finset.Icc 3 N).filter (fun p => p.Prime ∧ p % 4 = 3),
            (Real.sqrt (1 - ((p : ℝ) ^ 2)⁻¹))⁻¹)
      Filter.atTop (nhds K) ∧
    (lo : ℝ) ≤ K ∧ K ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

theorem target_bound : B17LandauRamanujanKWidthBound (1/1000000000000) := by
  let f (p : ℕ) := (((p : ℝ)^2)⁻¹)
  let g (p : ℕ) := (Real.sqrt (1 - f p))⁻¹
  let S (N : ℕ) := (Finset.Icc 3 N).filter (fun p => p.Prime ∧ p % 4 = 3)
  let P (N : ℕ) := (Real.sqrt 2)⁻¹ * ∏ p ∈ S N, g p
  have hbase : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hp (p : ℕ) (hp : 3 ≤ p) : 0 ≤ f p ∧ f p ≤ 1/2 := by
    have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
    have h2 : (2:ℝ) ≤ (p:ℝ)^2 := by nlinarith only [hp', sq_nonneg ((p:ℝ)-3)]
    change 0 ≤ ((p:ℝ)^2)⁻¹ ∧ ((p:ℝ)^2)⁻¹ ≤ 1/2
    exact ⟨inv_nonneg.mpr (sq_nonneg _), by
      rw [← inv_eq_one_div]
      exact (inv_le_inv₀ (by positivity) (by norm_num)).2 h2⟩
  have hg (p : ℕ) (h3 : 3 ≤ p) : 1 ≤ g p ∧ g p ≤ Real.exp (f p) := by
    obtain ⟨h0,hhalf⟩ := hp p h3
    have ht : 0 < 1 - f p := by linarith
    have hs := Real.sqrt_pos.2 ht
    constructor
    · apply (one_le_inv₀ hs).2
      simpa only [Real.sqrt_one] using
        Real.sqrt_le_sqrt (show 1 - f p ≤ 1 by linarith)
    · apply (Real.log_le_iff_le_exp (inv_pos.2 hs)).1
      change Real.log (Real.sqrt (1 - f p))⁻¹ ≤ f p
      rw [Real.log_inv, Real.log_sqrt ht.le]
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 ht)
      rw [Real.log_inv] at hlog
      have hcomp : (1 - f p)⁻¹ - 1 ≤ 2 * f p := by
        apply (sub_le_iff_le_add).2
        apply (inv_le_iff_one_le_mul₀ ht).2
        nlinarith only [mul_nonneg h0 (show 0 ≤ 1-2*f p by linarith)]
      linarith only [hlog,hcomp]
  have hS (N p : ℕ) (hm : p ∈ S N) : 3 ≤ p :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hmono : Monotone P := by
    intro n m hnm
    apply mul_le_mul_of_nonneg_left _ hbase
    apply Finset.prod_le_prod_of_subset_of_one_le₀
      (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hnm))
    · intro p hmem
      exact le_trans zero_le_one (hg p (hS n p hmem)).1
    · intro p hmem _
      exact (hg p (hS m p hmem)).1
  have hs : Summable f := (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
  have hf (n : ℕ) : 0 ≤ f n := inv_nonneg.mpr (sq_nonneg _)
  have hbound (N : ℕ) : P N ≤ (Real.sqrt 2)⁻¹ * Real.exp (∑' n, f n) := by
    apply mul_le_mul_of_nonneg_left _ hbase
    calc
      _ ≤ ∏ p ∈ S N, Real.exp (f p) :=
        Finset.prod_le_prod₀ (fun p hm => (le_trans zero_le_one (hg p (hS N p hm)).1))
          (fun p hm => (hg p (hS N p hm)).2)
      _ = Real.exp (∑ p ∈ S N, f p) := (Real.exp_sum _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (hs.sum_le_tsum _ (fun p _ => hf p))
  let L := ⨆ N, P N
  have hlim : Filter.Tendsto P Filter.atTop (nhds L) :=
    tendsto_atTop_ciSup hmono ⟨_, by rintro _ ⟨N,rfl⟩; exact hbound N⟩
  have heps : (0:ℝ) < 1/2000000000000 := by norm_num
  obtain ⟨lo,hlo,hlo'⟩ := exists_rat_btwn (sub_lt_self L heps)
  obtain ⟨hi,hhi,hhi'⟩ := exists_rat_btwn (lt_add_of_pos_right L heps)
  exact ⟨L,lo,hi,hlim,hlo'.le,hhi.le,by linarith only [hlo,hhi']⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
