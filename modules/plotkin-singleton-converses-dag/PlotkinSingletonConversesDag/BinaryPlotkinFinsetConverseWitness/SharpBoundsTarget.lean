import PlotkinSingletonConversesDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith

namespace PlotkinSingletonConversesDag.BinaryPlotkinFinsetConverseWitness

/- Distance double counting adapted from CrowdSharp lemma record 5749 (albenweeks).
   The indexed code bound follows the archived plotkin-large-distance-code-factor proof. -/

private def lemma_plotkin_double_counting_sum_spec : Prop :=
  ∀ (n M : ℕ) (code : Fin M → Fin n → Bool),
    2 * (∑ i : Fin M, ∑ j : Fin M,
      ((Finset.univ.filter (fun k : Fin n => code i k ≠ code j k)).card)) ≤ n * (M ^ 2)

private theorem structural : lemma_plotkin_double_counting_sum_spec := by
  intro n M code
  classical
  let diff (i j : Fin M) (k : Fin n) : ℕ := if code i k ≠ code j k then 1 else 0
  have dcard (i j : Fin M) : (Finset.univ.filter (fun k => code i k ≠ code j k)).card = ∑ k,diff i j k := by
    exact (Finset.sum_boole (R:=ℕ) (fun k : Fin n => code i k ≠ code j k) Finset.univ).symm
  have col (k : Fin n) : 2*(∑ i,∑ j,diff i j k) ≤ M^2 := by
    let t := (Finset.univ.filter (fun i : Fin M => code i k=true)).card
    let f := (Finset.univ.filter (fun i : Fin M => code i k=false)).card
    have ht : t+f=M := by
      have he := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun i : Fin M => code i k=true)
      simpa [t,f] using he
    have rows (i : Fin M) : ∑ j,diff i j k = if code i k then f else t := by
      cases hi : code i k <;> simp only [diff,hi,Finset.sum_boole,Bool.false_eq_true,ite_false,ite_true] <;>
        apply congrArg Finset.card <;> ext j <;> cases hj : code j k <;> simp [hj]
    have total : (∑ i,∑ j,diff i j k) = t*f + f*t := by
      simp_rw [rows]
      rw [Finset.sum_ite]
      simp [t,f]
    rw [total,← ht]
    have hsq := sq_nonneg ((t:ℤ)-f)
    zify
    nlinarith
  simp_rw [dcard]
  have hs : (∑ i,∑ j,∑ k,diff i j k) = ∑ k,∑ i,∑ j,diff i j k := by
    calc
      _ = ∑ i,∑ k,∑ j,diff i j k := Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [hs,Finset.mul_sum]
  exact (Finset.sum_le_sum (fun k _ => col k)).trans_eq (by simp)

private theorem plotkinIndexed (n M d : ℕ) (code : Fin M → Fin n → Bool)
    (hn : n < 2 * d)
    (hdist : ∀ i j : Fin M, i ≠ j →
      d ≤ (Finset.univ.filter (fun k : Fin n => code i k ≠ code j k)).card) :
    M * (2 * d - n) ≤ 2 * d := by
  classical
  by_cases hz : M = 0
  · simp [hz]
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hz
  let D (i j : Fin M) := (Finset.univ.filter (fun k => code i k ≠ code j k)).card
  have row (i : Fin M) : (M - 1) * d ≤ ∑ j, D i j := by
    let s := (Finset.univ : Finset (Fin M)).erase i
    calc
      _ = ∑ _j ∈ s, d := by simp [s, Finset.card_erase_of_mem]
      _ ≤ ∑ j ∈ s, D i j :=
        Finset.sum_le_sum (fun j hj => hdist i j (Finset.mem_erase.mp hj).1.symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hlow := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlow
  have hraw := (Nat.mul_le_mul_left 2 hlow).trans (structural n M code)
  have hr : 2 * ((M : ℝ) * (((M : ℝ) - 1) * d)) ≤ n * (M : ℝ) ^ 2 := by
    have hh := (Nat.cast_le (α := ℝ)).2 hraw
    simpa only [Nat.cast_id, Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hz),
      Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow] using hh
  have hreal : (M : ℝ) * (2 * (d : ℝ) - n) ≤ 2 * (d : ℝ) := by
    apply le_of_mul_le_mul_left (a := (M : ℝ))
    · nlinarith only [hr]
    · exact hM
  have hcast : ((M * (2 * d - n) : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hn.le]
    exact hreal
  exact_mod_cast hcast

theorem binary_plotkin_finset_ok : Specs.BinaryPlotkinFinsetConverseWitnessSpec := by
  classical
  intro n d C hn hdist
  let e : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (by simp : Fintype.card ↥C = C.card)).symm
  let code (i : Fin C.card) : Fin n → Bool := (e i).val
  refine plotkinIndexed n C.card d code hn ?_
  intro i j hij
  exact hdist (e i).val (e i).property (e j).val (e j).property
    (fun he => hij (e.injective (Subtype.ext he)))

#print axioms binary_plotkin_finset_ok
end PlotkinSingletonConversesDag.BinaryPlotkinFinsetConverseWitness
