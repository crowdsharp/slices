import DiscreteCheegerDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DiscreteCheegerDag.HardCheegerSweepCutCoareaWitness
open MeasureTheory

noncomputable section

private def edges {n : ℕ} (A : Fin n → Fin n → Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => A p.1 p.2 = true

private def boundary {n : ℕ} (A : Fin n → Fin n → Bool) (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ (Finset.univ \ S)).filter fun p => A p.1 p.2 = true).card

private theorem sumEdges {n : ℕ} (A : Fin n → Fin n → Bool) (F : Fin n × Fin n → ℝ) :
    (∑ p ∈ edges A, F p) = ∑ u, ∑ v, if A u v = true then F (u,v) else 0 := by
  rw [edges, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]

private theorem reverseEdges {n : ℕ} (A : Fin n → Fin n → Bool)
    (hSym : ∀ u v, A u v = A v u) (F : Fin n × Fin n → ℝ) :
    (∑ p ∈ edges A, F (p.2,p.1)) = ∑ p ∈ edges A, F p := by
  rw [sumEdges, sumEdges, Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hSym v u]

private theorem degreeSum {n d : ℕ} (A : Fin n → Fin n → Bool)
    (hDegree : ∀ u, (Finset.univ.filter (fun v => A u v = true)).card = d)
    (F : Fin n → ℝ) :
    (∑ p ∈ edges A, F p.1) = (d : ℝ) * ∑ u, F u := by
  rw [sumEdges]
  simp only [← Finset.sum_filter, Finset.sum_const, hDegree, nsmul_eq_mul, Finset.mul_sum]

private def step (a b : ℝ) : ℝ → ℝ :=
  (Set.Ico a b).indicator (fun _ => 1)

private theorem integrable_step (a b : ℝ) : Integrable (step a b) volume :=
  (integrable_indicator_iff measurableSet_Ico).2
    (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))

private theorem integral_step (a b : ℝ) : (∫ t, step a b t) = max (b - a) 0 := by
  rw [step, integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico]
  simp

private theorem sum_step_count {ι : Type} (s : Finset ι) (a b : ι → ℝ) (t : ℝ) :
    (∑ i ∈ s, step (a i) (b i) t) = ((s.filter fun i => a i ≤ t ∧ t < b i).card : ℝ) := by
  classical
  simp only [step, Set.indicator, Set.mem_Ico, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

theorem hard_cheeger_sweep_ok : Specs.HardCheegerSweepCutCoareaWitnessSpec := by
  classical
  intro n d A g m _ _ hm _ hSym hDegree hg hsupp hsuppHalf henergy
  let q (u : Fin n) := g u ^ 2
  let W := ∑ u, q u
  let C := Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ 2 * S.card ≤ n)
  let r (S : Finset (Fin n)) : ℝ := (boundary A S : ℝ) / (S.card : ℝ)
  let S₀ := Finset.univ.filter (fun u => 0 < g u)
  have hSC : S₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp, hsuppHalf⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image C r ⟨S₀, hSC⟩
  have hr : 0 ≤ r S := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hW : 0 < W := by
    have ⟨u, hu⟩ : S₀.Nonempty := Finset.card_pos.mp hsupp
    exact Finset.sum_pos' (fun v _ => sq_nonneg (g v))
      ⟨u, Finset.mem_univ _, sq_pos_of_pos (Finset.mem_filter.mp hu).2⟩
  let T (t : ℝ) := Finset.univ.filter (fun u => t < q u)
  let V (t : ℝ) := ∑ u, step 0 (q u) t
  let D (t : ℝ) := ∑ p ∈ edges A, step (q p.2) (q p.1) t
  have hD (t : ℝ) : D t = (boundary A (T t) : ℝ) := by
    dsimp only [D]
    rw [sum_step_count]
    congr 1
    unfold boundary
    congr 1
    ext p
    simp only [T, edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_sdiff, not_lt]
    tauto
  have lower (t : ℝ) : r S * V t ≤ D t := by
    by_cases ht : 0 ≤ t
    · have hVT : V t = ((T t).card : ℝ) := by
        dsimp only [V]
        rw [sum_step_count]
        simp [T, ht]
      rw [hVT, hD]
      by_cases hT : (T t).Nonempty
      · have hsub : T t ⊆ S₀ := by
          intro u hu
          have hu' : t < g u ^ 2 := (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra h
          have he : g u = 0 := le_antisymm (le_of_not_gt h) (hg u)
          simp [he, not_lt.mpr ht] at hu'
        have hsize := Finset.card_le_card hsub
        have hhalf : 2 * S₀.card ≤ n := hsuppHalf
        have hTC : T t ∈ C := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hT.card_pos, by omega⟩
        have hp : 0 < ((T t).card : ℝ) := Nat.cast_pos.mpr hT.card_pos
        exact (le_div_iff₀ hp).mp (hmin _ hTC)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
        simp [boundary]
    · have hV : V t = 0 := by simp [V, step, Set.indicator, ht]
      rw [hV, mul_zero, hD]
      exact Nat.cast_nonneg _
  have hVI : Integrable V volume := integrable_finsetSum _ (fun u _ => integrable_step 0 (q u))
  have hDI : Integrable D volume := integrable_finsetSum _ (fun p _ => integrable_step (q p.2) (q p.1))
  have hVIntegral : (∫ t, V t) = W := by
    dsimp only [V]
    rw [integral_finsetSum _ (fun u _ => integrable_step 0 (q u))]
    simp [integral_step, W, q, max_eq_left (sq_nonneg _)]
  let J := ∑ p ∈ edges A, max (q p.1 - q p.2) 0
  have hDIntegral : (∫ t, D t) = J := by
    dsimp only [D]
    rw [integral_finsetSum _ (fun p _ => integrable_step (q p.2) (q p.1))]
    simp only [integral_step, J]
  have hJ : r S * W ≤ J := by
    have h := integral_mono (hVI.const_mul (r S)) hDI lower
    rwa [integral_const_mul, hVIntegral, hDIntegral] at h
  have hJpos : 0 ≤ J := (mul_nonneg hr hW.le).trans hJ
  have hsymJ : 2 * J = ∑ p ∈ edges A, |q p.1 - q p.2| := by
    calc
      _ = J + J := by ring
      _ = ∑ p ∈ edges A, (max (q p.1 - q p.2) 0 + max (q p.2 - q p.1) 0) := by
        rw [Finset.sum_add_distrib, reverseEdges A hSym (fun p => max (q p.1 - q p.2) 0)]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        rcases le_total (q p.1) (q p.2) with h | h
        · simp [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
        · simp [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
  let E := ∑ p ∈ edges A, (g p.1 - g p.2) ^ 2
  let R := ∑ p ∈ edges A, (g p.1 + g p.2) ^ 2
  have hCS : (2 * J) ^ 2 ≤ E * R := by
    rw [hsymJ]
    have hterm (p : Fin n × Fin n) :
        |q p.1 - q p.2| = |g p.1 - g p.2| * (g p.1 + g p.2) := by
      rw [← abs_of_nonneg (add_nonneg (hg p.1) (hg p.2)), ← abs_mul]
      congr 1
      dsimp [q]
      ring
    simp_rw [hterm]
    simpa [E, R] using Finset.sum_mul_sq_le_sq_mul_sq (edges A)
      (fun p => |g p.1 - g p.2|) (fun p => g p.1 + g p.2)
  have hE : E ≤ 2 * m * W := by
    dsimp only [E]
    rw [sumEdges]
    change (1 / 2 : ℝ) * (∑ u, ∑ v, if A u v = true then (g u - g v) ^ 2 else 0) ≤ m * W at henergy
    nlinarith only [henergy]
  have hR : R ≤ 4 * (d : ℝ) * W := by
    have h₁ : R ≤ ∑ p ∈ edges A, (2 * q p.1 + 2 * q p.2) := by
      apply Finset.sum_le_sum
      intro p _
      dsimp [q]
      nlinarith only [sq_nonneg (g p.1 - g p.2)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      reverseEdges A hSym (fun p => q p.1), degreeSum A hDegree q] at h₁
    nlinarith only [h₁]
  have hRpos : 0 ≤ R := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hprod : E * R ≤ (2 * m * W) * (4 * (d : ℝ) * W) :=
    mul_le_mul hE hR hRpos (mul_nonneg (mul_nonneg zero_le_two hm) hW.le)
  have hRJ : (r S * W) ^ 2 ≤ J ^ 2 := (sq_le_sq₀ (mul_nonneg hr hW.le) hJpos).2 hJ
  have hr2W : (r S) ^ 2 * W ^ 2 ≤ (2 * (d : ℝ) * m) * W ^ 2 := by
    nlinarith only [hCS.trans hprod, hRJ]
  have hr2 := (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hW)).mp hr2W
  obtain ⟨hSpos, hShalf⟩ := (Finset.mem_filter.mp hS).2
  have hp : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
  refine ⟨S, hSpos, hShalf, ?_⟩
  have hf := mul_le_mul_of_nonneg_right hr2 (sq_nonneg (S.card : ℝ))
  change ((boundary A S : ℝ) / S.card) ^ 2 * (S.card : ℝ) ^ 2 ≤ _ at hf
  rw [← mul_pow, div_mul_cancel₀ _ hp.ne'] at hf
  exact hf

end

end DiscreteCheegerDag.HardCheegerSweepCutCoareaWitness

#print axioms DiscreteCheegerDag.HardCheegerSweepCutCoareaWitness.hard_cheeger_sweep_ok
