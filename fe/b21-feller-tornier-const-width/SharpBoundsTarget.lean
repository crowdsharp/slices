import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
open Classical
namespace SharpBounds

/-- Airtight Mathlib-bound spec: Feller–Tornier constant `1/2 + (1/2) * ∏_p (1 - 2/p²)`
    lies in `[a, b]` with `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B21FellerTornierConstWidthBound (W : ℝ) : Prop :=
  ∃ (P : ℝ) (lo hi : ℚ),
    Filter.Tendsto
      (fun N : ℕ => ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 - 2 / (p : ℝ) ^ 2))
      Filter.atTop (nhds P) ∧
    (lo : ℝ) ≤ (1 + P) / 2 ∧ (1 + P) / 2 ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

end SharpBounds

namespace SharpBounds
open Filter Finset
private def partialProduct (f : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∏ p ∈ (Icc 2 n).filter Nat.Prime, f p

private theorem product_window (f : ℕ → ℚ)
    (hf : ∀ p : ℕ, 2 ≤ p → 0 ≤ f p ∧ f p ≤ 1 ∧ 1-f p ≤ 3/(p:ℚ)^2)
    (D : ℕ) (hD : 1 ≤ D) :
    ∃ L : ℝ, Tendsto (fun n => (partialProduct f n : ℝ)) atTop (nhds L) ∧
      ((partialProduct f D - 3/(D:ℚ) : ℚ):ℝ) ≤ L ∧ L ≤ (partialProduct f D : ℝ) := by
  have hp (n) : 0 ≤ partialProduct f n := Finset.prod_nonneg fun p h =>
    (hf p (mem_Icc.mp (mem_filter.mp h).1).1).1
  have hu (n) : partialProduct f n ≤ 1 := Finset.prod_le_one₀ (fun p h =>
    (hf p (mem_Icc.mp (mem_filter.mp h).1).1).1) (fun p h =>
    (hf p (mem_Icc.mp (mem_filter.mp h).1).1).2.1)
  have anti : Antitone (partialProduct f) := by
    intro i j hij
    apply Finset.prod_le_prod_of_subset_of_le_one₀
    · exact Finset.filter_subset_filter _ (Icc_subset_Icc_right hij)
    · intro p h; exact (hf p (mem_Icc.mp (mem_filter.mp h).1).1).1
    · intro p h _; exact (hf p (mem_Icc.mp (mem_filter.mp h).1).1).2.1
  have ar : Antitone (fun n => (partialProduct f n:ℝ)) := fun a b h => by dsimp only; exact_mod_cast anti h
  have ht := tendsto_atTop_ciInf ar (show BddBelow (Set.range fun n => (partialProduct f n:ℝ)) from
    ⟨0,by rintro _ ⟨n,rfl⟩; dsimp only; exact_mod_cast hp n⟩)
  refine ⟨_,ht,ge_of_tendsto ht ?_,ciInf_le ⟨0,by rintro _ ⟨n,rfl⟩; dsimp only; exact_mod_cast hp n⟩ D⟩
  filter_upwards [eventually_ge_atTop D] with n hn
  have bound : partialProduct f D - 3/(D:ℚ) ≤ partialProduct f n - 3/(n:ℚ) := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      apply ih.trans
      have hpos : 0 < (n:ℚ) := by exact_mod_cast (show 0<n by omega)
      have hpos' : 0 < (n:ℚ)+1 := by positivity
      have hset : (Icc 2 (n+1)).filter Nat.Prime =
          if (n+1).Prime then insert (n+1) ((Icc 2 n).filter Nat.Prime) else (Icc 2 n).filter Nat.Prime := by
        split <;> ext j <;> simp_all only [mem_filter,mem_Icc,mem_insert] <;> grind
      have step : partialProduct f n - partialProduct f (n+1) ≤ 3/((n:ℚ)+1)^2 := by
        unfold partialProduct at ⊢
        rw [hset]
        split
        · rw [prod_insert (by simp)]
          have h := hf (n+1) (by omega)
          change partialProduct f n - f (n+1)*partialProduct f n ≤ _
          calc
            _ = partialProduct f n*(1-f (n+1)) := by ring
            _ ≤ 1*(1-f (n+1)) := mul_le_mul_of_nonneg_right (hu n) (sub_nonneg.mpr h.2.1)
            _ ≤ _ := by simpa using h.2.2
        · simp; positivity
      have htelescope : 3/((n:ℚ)+1)^2 ≤ 3/(n:ℚ) - 3/((n:ℚ)+1) := by
        field_simp
        nlinarith
      push_cast
      linarith
  exact_mod_cast bound.trans (sub_le_self _ (by positivity))

theorem target_bound : B21FellerTornierConstWidthBound (1/10000000000) := by
  let f : ℕ → ℚ := fun p => 1 - 2 / (p : ℚ) ^ 2
  have hf (p : ℕ) (hp : 2 ≤ p) : 0 ≤ f p ∧ f p ≤ 1 ∧ 1-f p ≤ 3/(p:ℚ)^2 := by
    have h : (2:ℚ) ≤ p := by exact_mod_cast hp
    have h' : 0 < (p:ℚ) := by linarith
    dsimp [f]
    constructor
    · field_simp
      nlinarith [mul_nonneg (show 0 ≤ (p:ℚ)-2 by linarith) (sq_nonneg (p:ℚ)),sq_nonneg ((p:ℚ)-2)]
    constructor
    · field_simp
      nlinarith
    · field_simp
      nlinarith [sq_nonneg ((p:ℚ)-1), mul_nonneg (show 0 ≤ (p:ℚ)-2 by linarith) (sq_nonneg (p:ℚ))]
  let D : ℕ := 30000000000
  let u := partialProduct f D
  obtain ⟨L,ht,hl,hu⟩ := product_window f hf D (by decide)
  refine ⟨L,(1 + (u - 3/(D:ℚ)))/2, (1+u)/2,?_,?_,?_,?_⟩
  · simpa [partialProduct,f] using ht
  · push_cast at hl ⊢; dsimp only [u]; linarith
  · push_cast; dsimp only [u]; linarith
  · push_cast
    dsimp only [D]
    ring_nf <;> norm_num
end SharpBounds
#print axioms SharpBounds.target_bound
