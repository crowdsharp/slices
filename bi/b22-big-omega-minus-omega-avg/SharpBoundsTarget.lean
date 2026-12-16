/- CrowdSharp Record #31744 | b22-big-omega-minus-omega-avg = 5.0027e-04 (50027/100000000) (exact: 50027/100000000)
   Contributor: albenweeks (solver)
   Offsite credit: N/A | Source: N/A
   Reference: https://github.com/crowdsharp/slices/tree/main/bi/b22-big-omega-minus-omega-avg
   SHA-256: c7715eaf325fd42dce9bdd7183d0a4d7c5514163f78451889e485d121e95bb74
-/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000



namespace SharpBounds

/-- Airtight Mathlib-bound spec: the prime excess constant `∑_p 1 / (p * (p - 1))`
    lies in a certified rational interval `[lo, hi]` (`lo, hi : ℚ`) of width `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B22BigOmegaMinusOmegaAvgBound (W : ℝ) : Prop :=
  let cEx : ℝ := ∑' p : ℕ, if p.Prime then ((p : ℝ) * ((p : ℝ) - 1))⁻¹ else 0
  ∃ (lo hi : ℚ), (lo : ℝ) ≤ cEx ∧ cEx ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

open Filter

private noncomputable def excessTerm (p : ℕ) : ℝ :=
  if p.Prime then ((p : ℝ) * ((p : ℝ) - 1))⁻¹ else 0

private theorem excess_nonneg (p : ℕ) : 0 ≤ excessTerm p := by
  unfold excessTerm
  split
  · rename_i hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    apply inv_nonneg.mpr
    exact mul_nonneg (by linarith) (by linarith)
  · exact le_rfl

private theorem reciprocal_tail (B : ℝ) (hB : 1 ≤ B) :
    HasSum (fun i : ℕ => (((i : ℝ) + B + 1) * ((i : ℝ) + B))⁻¹) B⁻¹ := by
  have h0 (i : ℕ) : 0 < (i : ℝ) + B := by positivity
  have step (i : ℕ) :
      (((i : ℝ) + B + 1) * ((i : ℝ) + B))⁻¹ =
        ((i : ℝ) + B)⁻¹ - (((i : ℝ) + B) + 1)⁻¹ := by
    have hi := h0 i
    have hp : 0 < (i : ℝ) + B + 1 := by linarith
    field_simp
    <;> ring
  have hsum (n : ℕ) :
      (∑ i ∈ Finset.range n, (((i : ℝ) + B + 1) * ((i : ℝ) + B))⁻¹) =
        B⁻¹ - ((n : ℝ) + B)⁻¹ := by
    induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add, sub_self]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, step]
      push_cast
      ring
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity) _).mpr ?_
  simp_rw [hsum]
  have ht := tendsto_atTop_add_const_right atTop B (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [sub_zero, Function.comp_apply] using
    (tendsto_const_nhds (x := B⁻¹)).sub (tendsto_inv_atTop_zero.comp ht)

private theorem excess_enclosure (N : ℕ) (hN : 2 ≤ N) :
    let a := ∑ i ∈ Finset.range N, excessTerm i
    a ≤ ∑' p, excessTerm p ∧ (∑' p, excessTerm p) ≤ a + ((N : ℝ) - 1)⁻¹ := by
  let B : ℝ := (N : ℝ) - 1
  let g (i : ℕ) := (((i : ℝ) + B + 1) * ((i : ℝ) + B))⁻¹
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hgs : HasSum g B⁻¹ := reciprocal_tail B hB
  have hle (i : ℕ) : excessTerm (i+N) ≤ g i := by
    have he : (((i+N : ℕ):ℝ) * (((i+N : ℕ):ℝ)-1))⁻¹ = g i := by
      dsimp [g, B]
      push_cast
      ring
    unfold excessTerm
    split
    · exact he.le
    · dsimp [g]
      positivity
  have ht : Summable (fun i => excessTerm (i+N)) :=
    hgs.summable.of_nonneg_of_le (fun i => excess_nonneg (i+N)) hle
  have hs : Summable excessTerm := (summable_nat_add_iff N).mp ht
  constructor
  · exact hs.sum_le_tsum _ (fun p _ => excess_nonneg p)
  · rw [← hs.sum_add_tsum_nat_add N]
    exact add_le_add_right ((ht.tsum_le_tsum hle hgs.summable).trans_eq hgs.tsum_eq) _

private theorem excess_block_0 :
    (764554087758/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (0+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (0+i)) ≤ (764554087759/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_25 :
    (764554087758/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm i) ∧
      (∑ i ∈ Finset.range 25, excessTerm i) ≤ (764554087759/1000000000000 : ℝ) := by
  simpa only [Nat.zero_add] using excess_block_0

private theorem excess_block_25 :
    (4683547305/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (25+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (25+i)) ≤ (4683547306/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_50 :
    (769237635063/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 50, excessTerm i) ∧
      (∑ i ∈ Finset.range 50, excessTerm i) ≤ (769237635065/1000000000000 : ℝ) := by
  rw [show 50 = 25+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_25.1, excess_block_25.1]
  · linarith only [excess_prefix_25.2, excess_block_25.2]

private theorem excess_block_50 :
    (1545903526/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (50+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (50+i)) ≤ (1545903527/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_75 :
    (770783538589/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 75, excessTerm i) ∧
      (∑ i ∈ Finset.range 75, excessTerm i) ≤ (770783538592/1000000000000 : ℝ) := by
  rw [show 75 = 50+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_50.1, excess_block_50.1]
  · linarith only [excess_prefix_50.2, excess_block_50.2]

private theorem excess_block_75 :
    (544283776/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (75+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (75+i)) ≤ (544283777/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_100 :
    (771327822365/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 100, excessTerm i) ∧
      (∑ i ∈ Finset.range 100, excessTerm i) ≤ (771327822369/1000000000000 : ℝ) := by
  rw [show 100 = 75+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_75.1, excess_block_75.1]
  · linarith only [excess_prefix_75.2, excess_block_75.2]

private theorem excess_block_100 :
    (446322716/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (100+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (100+i)) ≤ (446322717/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_125 :
    (771774145081/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 125, excessTerm i) ∧
      (∑ i ∈ Finset.range 125, excessTerm i) ≤ (771774145086/1000000000000 : ℝ) := by
  rw [show 125 = 100+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_100.1, excess_block_100.1]
  · linarith only [excess_prefix_100.2, excess_block_100.2]

private theorem excess_block_125 :
    (272362766/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (125+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (125+i)) ≤ (272362767/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_150 :
    (772046507847/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 150, excessTerm i) ∧
      (∑ i ∈ Finset.range 150, excessTerm i) ≤ (772046507853/1000000000000 : ℝ) := by
  rw [show 150 = 125+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_125.1, excess_block_125.1]
  · linarith only [excess_prefix_125.2, excess_block_125.2]

private theorem excess_block_150 :
    (192529051/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (150+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (150+i)) ≤ (192529052/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_175 :
    (772239036898/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 175, excessTerm i) ∧
      (∑ i ∈ Finset.range 175, excessTerm i) ≤ (772239036905/1000000000000 : ℝ) := by
  rw [show 175 = 150+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_150.1, excess_block_150.1]
  · linarith only [excess_prefix_150.2, excess_block_150.2]

private theorem excess_block_175 :
    (167899116/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (175+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (175+i)) ≤ (167899117/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_200 :
    (772406936014/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 200, excessTerm i) ∧
      (∑ i ∈ Finset.range 200, excessTerm i) ≤ (772406936022/1000000000000 : ℝ) := by
  rw [show 200 = 175+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_175.1, excess_block_175.1]
  · linarith only [excess_prefix_175.2, excess_block_175.2]

private theorem excess_block_200 :
    (42767840/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (200+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (200+i)) ≤ (42767841/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_225 :
    (772449703854/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 225, excessTerm i) ∧
      (∑ i ∈ Finset.range 225, excessTerm i) ≤ (772449703863/1000000000000 : ℝ) := by
  rw [show 225 = 200+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_200.1, excess_block_200.1]
  · linarith only [excess_prefix_200.2, excess_block_200.2]

private theorem excess_block_225 :
    (92013763/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (225+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (225+i)) ≤ (92013764/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_250 :
    (772541717617/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 250, excessTerm i) ∧
      (∑ i ∈ Finset.range 250, excessTerm i) ≤ (772541717627/1000000000000 : ℝ) := by
  rw [show 250 = 225+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_225.1, excess_block_225.1]
  · linarith only [excess_prefix_225.2, excess_block_225.2]

private theorem excess_block_250 :
    (73186163/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (250+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (250+i)) ≤ (73186164/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_275 :
    (772614903780/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 275, excessTerm i) ∧
      (∑ i ∈ Finset.range 275, excessTerm i) ≤ (772614903791/1000000000000 : ℝ) := by
  rw [show 275 = 250+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_250.1, excess_block_250.1]
  · linarith only [excess_prefix_250.2, excess_block_250.2]

private theorem excess_block_275 :
    (50008449/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (275+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (275+i)) ≤ (50008450/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_300 :
    (772664912229/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 300, excessTerm i) ∧
      (∑ i ∈ Finset.range 300, excessTerm i) ≤ (772664912241/1000000000000 : ℝ) := by
  rw [show 300 = 275+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_275.1, excess_block_275.1]
  · linarith only [excess_prefix_275.2, excess_block_275.2]

private theorem excess_block_300 :
    (41240089/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (300+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (300+i)) ≤ (41240090/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_325 :
    (772706152318/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 325, excessTerm i) ∧
      (∑ i ∈ Finset.range 325, excessTerm i) ≤ (772706152331/1000000000000 : ℝ) := by
  rw [show 325 = 300+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_300.1, excess_block_300.1]
  · linarith only [excess_prefix_300.2, excess_block_300.2]

private theorem excess_block_325 :
    (34549155/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (325+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (325+i)) ≤ (34549156/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_350 :
    (772740701473/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 350, excessTerm i) ∧
      (∑ i ∈ Finset.range 350, excessTerm i) ≤ (772740701487/1000000000000 : ℝ) := by
  rw [show 350 = 325+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_325.1, excess_block_325.1]
  · linarith only [excess_prefix_325.2, excess_block_325.2]

private theorem excess_block_350 :
    (30480362/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (350+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (350+i)) ≤ (30480363/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_375 :
    (772771181835/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 375, excessTerm i) ∧
      (∑ i ∈ Finset.range 375, excessTerm i) ≤ (772771181850/1000000000000 : ℝ) := by
  rw [show 375 = 350+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_350.1, excess_block_350.1]
  · linarith only [excess_prefix_350.2, excess_block_350.2]

private theorem excess_block_375 :
    (26801545/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (375+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (375+i)) ≤ (26801546/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_400 :
    (772797983380/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 400, excessTerm i) ∧
      (∑ i ∈ Finset.range 400, excessTerm i) ≤ (772797983396/1000000000000 : ℝ) := by
  rw [show 400 = 375+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_375.1, excess_block_375.1]
  · linarith only [excess_prefix_375.2, excess_block_375.2]

private theorem excess_block_400 :
    (23592152/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (400+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (400+i)) ≤ (23592153/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_425 :
    (772821575532/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 425, excessTerm i) ∧
      (∑ i ∈ Finset.range 425, excessTerm i) ≤ (772821575549/1000000000000 : ℝ) := by
  rw [show 425 = 400+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_400.1, excess_block_400.1]
  · linarith only [excess_prefix_400.2, excess_block_400.2]

private theorem excess_block_425 :
    (26020928/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (425+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (425+i)) ≤ (26020929/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_450 :
    (772847596460/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 450, excessTerm i) ∧
      (∑ i ∈ Finset.range 450, excessTerm i) ≤ (772847596478/1000000000000 : ℝ) := by
  rw [show 450 = 425+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_425.1, excess_block_425.1]
  · linarith only [excess_prefix_425.2, excess_block_425.2]

private theorem excess_block_450 :
    (18784369/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (450+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (450+i)) ≤ (18784370/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_475 :
    (772866380829/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 475, excessTerm i) ∧
      (∑ i ∈ Finset.range 475, excessTerm i) ≤ (772866380848/1000000000000 : ℝ) := by
  rw [show 475 = 450+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_450.1, excess_block_450.1]
  · linarith only [excess_prefix_450.2, excess_block_450.2]

private theorem excess_block_475 :
    (16773176/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (475+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (475+i)) ≤ (16773177/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_500 :
    (772883154005/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 500, excessTerm i) ∧
      (∑ i ∈ Finset.range 500, excessTerm i) ≤ (772883154025/1000000000000 : ℝ) := by
  rw [show 500 = 475+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_475.1, excess_block_475.1]
  · linarith only [excess_prefix_475.2, excess_block_475.2]

private theorem excess_block_500 :
    (15181746/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (500+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (500+i)) ≤ (15181747/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_525 :
    (772898335751/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 525, excessTerm i) ∧
      (∑ i ∈ Finset.range 525, excessTerm i) ≤ (772898335772/1000000000000 : ℝ) := by
  rw [show 525 = 500+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_500.1, excess_block_500.1]
  · linarith only [excess_prefix_500.2, excess_block_500.2]

private theorem excess_block_525 :
    (6771282/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (525+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (525+i)) ≤ (6771283/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_550 :
    (772905107033/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 550, excessTerm i) ∧
      (∑ i ∈ Finset.range 550, excessTerm i) ≤ (772905107055/1000000000000 : ℝ) := by
  rw [show 550 = 525+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_525.1, excess_block_525.1]
  · linarith only [excess_prefix_525.2, excess_block_525.2]

private theorem excess_block_550 :
    (12556126/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (550+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (550+i)) ≤ (12556127/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_575 :
    (772917663159/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 575, excessTerm i) ∧
      (∑ i ∈ Finset.range 575, excessTerm i) ≤ (772917663182/1000000000000 : ℝ) := by
  rw [show 575 = 550+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_550.1, excess_block_550.1]
  · linarith only [excess_prefix_550.2, excess_block_550.2]

private theorem excess_block_575 :
    (11556256/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (575+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (575+i)) ≤ (11556257/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_600 :
    (772929219415/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 600, excessTerm i) ∧
      (∑ i ∈ Finset.range 600, excessTerm i) ≤ (772929219439/1000000000000 : ℝ) := by
  rw [show 600 = 575+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_575.1, excess_block_575.1]
  · linarith only [excess_prefix_575.2, excess_block_575.2]

private theorem excess_block_600 :
    (13402444/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (600+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (600+i)) ≤ (13402445/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_625 :
    (772942621859/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 625, excessTerm i) ∧
      (∑ i ∈ Finset.range 625, excessTerm i) ≤ (772942621884/1000000000000 : ℝ) := by
  rw [show 625 = 600+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_600.1, excess_block_600.1]
  · linarith only [excess_prefix_600.2, excess_block_600.2]

private theorem excess_block_625 :
    (9768138/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (625+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (625+i)) ≤ (9768139/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_650 :
    (772952389997/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 650, excessTerm i) ∧
      (∑ i ∈ Finset.range 650, excessTerm i) ≤ (772952390023/1000000000000 : ℝ) := by
  rw [show 650 = 625+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_625.1, excess_block_625.1]
  · linarith only [excess_prefix_625.2, excess_block_625.2]

private theorem excess_block_650 :
    (9158267/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (650+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (650+i)) ≤ (9158268/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_675 :
    (772961548264/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 675, excessTerm i) ∧
      (∑ i ∈ Finset.range 675, excessTerm i) ≤ (772961548291/1000000000000 : ℝ) := by
  rw [show 675 = 650+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_650.1, excess_block_650.1]
  · linarith only [excess_prefix_650.2, excess_block_650.2]

private theorem excess_block_675 :
    (6429242/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (675+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (675+i)) ≤ (6429243/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_700 :
    (772967977506/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 700, excessTerm i) ∧
      (∑ i ∈ Finset.range 700, excessTerm i) ≤ (772967977534/1000000000000 : ℝ) := by
  rw [show 700 = 675+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_675.1, excess_block_675.1]
  · linarith only [excess_prefix_675.2, excess_block_675.2]

private theorem excess_block_700 :
    (5967124/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (700+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (700+i)) ≤ (5967125/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_725 :
    (772973944630/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 725, excessTerm i) ∧
      (∑ i ∈ Finset.range 725, excessTerm i) ≤ (772973944659/1000000000000 : ℝ) := by
  rw [show 725 = 700+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_700.1, excess_block_700.1]
  · linarith only [excess_prefix_700.2, excess_block_700.2]

private theorem excess_block_725 :
    (7405840/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (725+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (725+i)) ≤ (7405841/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_750 :
    (772981350470/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 750, excessTerm i) ∧
      (∑ i ∈ Finset.range 750, excessTerm i) ≤ (772981350500/1000000000000 : ℝ) := by
  rw [show 750 = 725+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_725.1, excess_block_725.1]
  · linarith only [excess_prefix_725.2, excess_block_725.2]

private theorem excess_block_750 :
    (8620740/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (750+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (750+i)) ≤ (8620741/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_775 :
    (772989971210/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 775, excessTerm i) ∧
      (∑ i ∈ Finset.range 775, excessTerm i) ≤ (772989971241/1000000000000 : ℝ) := by
  rw [show 775 = 750+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_750.1, excess_block_750.1]
  · linarith only [excess_prefix_750.2, excess_block_750.2]

private theorem excess_block_775 :
    (3192863/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (775+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (775+i)) ≤ (3192864/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_800 :
    (772993164073/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 800, excessTerm i) ∧
      (∑ i ∈ Finset.range 800, excessTerm i) ≤ (772993164105/1000000000000 : ℝ) := by
  rw [show 800 = 775+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_775.1, excess_block_775.1]
  · linarith only [excess_prefix_775.2, excess_block_775.2]

private theorem excess_block_800 :
    (6015679/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (800+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (800+i)) ≤ (6015680/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_825 :
    (772999179752/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 825, excessTerm i) ∧
      (∑ i ∈ Finset.range 825, excessTerm i) ≤ (772999179785/1000000000000 : ℝ) := by
  rw [show 825 = 800+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_800.1, excess_block_800.1]
  · linarith only [excess_prefix_800.2, excess_block_800.2]

private theorem excess_block_825 :
    (4343070/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (825+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (825+i)) ≤ (4343071/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_850 :
    (773003522822/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 850, excessTerm i) ∧
      (∑ i ∈ Finset.range 850, excessTerm i) ≤ (773003522856/1000000000000 : ℝ) := by
  rw [show 850 = 825+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_825.1, excess_block_825.1]
  · linarith only [excess_prefix_825.2, excess_block_825.2]

private theorem excess_block_850 :
    (5440200/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (850+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (850+i)) ≤ (5440201/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_875 :
    (773008963022/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 875, excessTerm i) ∧
      (∑ i ∈ Finset.range 875, excessTerm i) ≤ (773008963057/1000000000000 : ℝ) := by
  rw [show 875 = 850+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_850.1, excess_block_850.1]
  · linarith only [excess_prefix_850.2, excess_block_850.2]

private theorem excess_block_875 :
    (5147985/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (875+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (875+i)) ≤ (5147986/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_900 :
    (773014111007/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 900, excessTerm i) ∧
      (∑ i ∈ Finset.range 900, excessTerm i) ≤ (773014111043/1000000000000 : ℝ) := by
  rw [show 900 = 875+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_875.1, excess_block_875.1]
  · linarith only [excess_prefix_875.2, excess_block_875.2]

private theorem excess_block_900 :
    (3608521/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (900+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (900+i)) ≤ (3608522/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_925 :
    (773017719528/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 925, excessTerm i) ∧
      (∑ i ∈ Finset.range 925, excessTerm i) ≤ (773017719565/1000000000000 : ℝ) := by
  rw [show 925 = 900+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_900.1, excess_block_900.1]
  · linarith only [excess_prefix_900.2, excess_block_900.2]

private theorem excess_block_925 :
    (4546925/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (925+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (925+i)) ≤ (4546926/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_950 :
    (773022266453/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 950, excessTerm i) ∧
      (∑ i ∈ Finset.range 950, excessTerm i) ≤ (773022266491/1000000000000 : ℝ) := by
  rw [show 950 = 925+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_925.1, excess_block_925.1]
  · linarith only [excess_prefix_925.2, excess_block_925.2]

private theorem excess_block_950 :
    (3234466/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (950+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (950+i)) ≤ (3234467/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_975 :
    (773025500919/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 975, excessTerm i) ∧
      (∑ i ∈ Finset.range 975, excessTerm i) ≤ (773025500958/1000000000000 : ℝ) := by
  rw [show 975 = 950+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_950.1, excess_block_950.1]
  · linarith only [excess_prefix_950.2, excess_block_950.2]

private theorem excess_block_975 :
    (4110963/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (975+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (975+i)) ≤ (4110964/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1000 :
    (773029611882/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1000, excessTerm i) ∧
      (∑ i ∈ Finset.range 1000, excessTerm i) ≤ (773029611922/1000000000000 : ℝ) := by
  rw [show 1000 = 975+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_975.1, excess_block_975.1]
  · linarith only [excess_prefix_975.2, excess_block_975.2]

private theorem excess_block_1000 :
    (3882905/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1000+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1000+i)) ≤ (3882906/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1025 :
    (773033494787/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1025, excessTerm i) ∧
      (∑ i ∈ Finset.range 1025, excessTerm i) ≤ (773033494828/1000000000000 : ℝ) := by
  rw [show 1025 = 1000+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1000.1, excess_block_1000.1]
  · linarith only [excess_prefix_1000.2, excess_block_1000.2]

private theorem excess_block_1025 :
    (3716574/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1025+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1025+i)) ≤ (3716575/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1050 :
    (773037211361/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1050, excessTerm i) ∧
      (∑ i ∈ Finset.range 1050, excessTerm i) ≤ (773037211403/1000000000000 : ℝ) := by
  rw [show 1050 = 1025+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1025.1, excess_block_1025.1]
  · linarith only [excess_prefix_1025.2, excess_block_1025.2]

private theorem excess_block_1050 :
    (3557030/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1050+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1050+i)) ≤ (3557031/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1075 :
    (773040768391/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1075, excessTerm i) ∧
      (∑ i ∈ Finset.range 1075, excessTerm i) ≤ (773040768434/1000000000000 : ℝ) := by
  rw [show 1075 = 1050+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1050.1, excess_block_1050.1]
  · linarith only [excess_prefix_1050.2, excess_block_1050.2]

private theorem excess_block_1075 :
    (3357583/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1075+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1075+i)) ≤ (3357584/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1100 :
    (773044125974/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1100, excessTerm i) ∧
      (∑ i ∈ Finset.range 1100, excessTerm i) ≤ (773044126018/1000000000000 : ℝ) := by
  rw [show 1100 = 1075+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1075.1, excess_block_1075.1]
  · linarith only [excess_prefix_1075.2, excess_block_1075.2]

private theorem excess_block_1100 :
    (3232370/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1100+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1100+i)) ≤ (3232371/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1125 :
    (773047358344/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1125, excessTerm i) ∧
      (∑ i ∈ Finset.range 1125, excessTerm i) ≤ (773047358389/1000000000000 : ℝ) := by
  rw [show 1125 = 1100+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1100.1, excess_block_1100.1]
  · linarith only [excess_prefix_1100.2, excess_block_1100.2]

private theorem excess_block_1125 :
    (785230/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1125+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1125+i)) ≤ (785231/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1150 :
    (773048143574/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1150, excessTerm i) ∧
      (∑ i ∈ Finset.range 1150, excessTerm i) ≤ (773048143620/1000000000000 : ℝ) := by
  rw [show 1150 = 1125+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1125.1, excess_block_1125.1]
  · linarith only [excess_prefix_1125.2, excess_block_1125.2]

private theorem excess_block_1150 :
    (2978213/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1150+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1150+i)) ≤ (2978214/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1175 :
    (773051121787/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1175, excessTerm i) ∧
      (∑ i ∈ Finset.range 1175, excessTerm i) ≤ (773051121834/1000000000000 : ℝ) := by
  rw [show 1175 = 1150+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1150.1, excess_block_1150.1]
  · linarith only [excess_prefix_1150.2, excess_block_1150.2]

private theorem excess_block_1175 :
    (2131120/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1175+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1175+i)) ≤ (2131121/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1200 :
    (773053252907/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1200, excessTerm i) ∧
      (∑ i ∈ Finset.range 1200, excessTerm i) ≤ (773053252955/1000000000000 : ℝ) := by
  rw [show 1200 = 1175+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1175.1, excess_block_1175.1]
  · linarith only [excess_prefix_1175.2, excess_block_1175.2]

private theorem excess_block_1200 :
    (2718917/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1200+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1200+i)) ≤ (2718918/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1225 :
    (773055971824/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1225, excessTerm i) ∧
      (∑ i ∈ Finset.range 1225, excessTerm i) ≤ (773055971873/1000000000000 : ℝ) := by
  rw [show 1225 = 1200+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1200.1, excess_block_1200.1]
  · linarith only [excess_prefix_1200.2, excess_block_1200.2]

private theorem excess_block_1225 :
    (2618632/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1225+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1225+i)) ≤ (2618633/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1250 :
    (773058590456/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1250, excessTerm i) ∧
      (∑ i ∈ Finset.range 1250, excessTerm i) ≤ (773058590506/1000000000000 : ℝ) := by
  rw [show 1250 = 1225+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1225.1, excess_block_1225.1]
  · linarith only [excess_prefix_1225.2, excess_block_1225.2]

private theorem excess_block_1250 :
    (631384/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1250+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1250+i)) ≤ (631385/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1275 :
    (773059221840/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1275, excessTerm i) ∧
      (∑ i ∈ Finset.range 1275, excessTerm i) ≤ (773059221891/1000000000000 : ℝ) := by
  rw [show 1275 = 1250+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1250.1, excess_block_1250.1]
  · linarith only [excess_prefix_1250.2, excess_block_1250.2]

private theorem excess_block_1275 :
    (3631162/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1275+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1275+i)) ≤ (3631163/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1300 :
    (773062853002/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1300, excessTerm i) ∧
      (∑ i ∈ Finset.range 1300, excessTerm i) ≤ (773062853054/1000000000000 : ℝ) := by
  rw [show 1300 = 1275+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1275.1, excess_block_1275.1]
  · linarith only [excess_prefix_1275.2, excess_block_1275.2]

private theorem excess_block_1300 :
    (2915265/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1300+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1300+i)) ≤ (2915266/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1325 :
    (773065768267/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1325, excessTerm i) ∧
      (∑ i ∈ Finset.range 1325, excessTerm i) ≤ (773065768320/1000000000000 : ℝ) := by
  rw [show 1325 = 1300+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1300.1, excess_block_1300.1]
  · linarith only [excess_prefix_1300.2, excess_block_1300.2]

private theorem excess_block_1325 :
    (568310/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1325+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1325+i)) ≤ (568311/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1350 :
    (773066336577/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1350, excessTerm i) ∧
      (∑ i ∈ Finset.range 1350, excessTerm i) ≤ (773066336631/1000000000000 : ℝ) := by
  rw [show 1350 = 1325+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1325.1, excess_block_1325.1]
  · linarith only [excess_prefix_1325.2, excess_block_1325.2]

private theorem excess_block_1350 :
    (1606640/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1350+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1350+i)) ≤ (1606641/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1375 :
    (773067943217/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1375, excessTerm i) ∧
      (∑ i ∈ Finset.range 1375, excessTerm i) ≤ (773067943272/1000000000000 : ℝ) := by
  rw [show 1375 = 1350+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1350.1, excess_block_1350.1]
  · linarith only [excess_prefix_1350.2, excess_block_1350.2]

private theorem excess_block_1375 :
    (1036018/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1375+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1375+i)) ≤ (1036019/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1400 :
    (773068979235/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1400, excessTerm i) ∧
      (∑ i ∈ Finset.range 1400, excessTerm i) ≤ (773068979291/1000000000000 : ℝ) := by
  rw [show 1400 = 1375+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1375.1, excess_block_1375.1]
  · linarith only [excess_prefix_1375.2, excess_block_1375.2]

private theorem excess_block_1400 :
    (998256/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1400+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1400+i)) ≤ (998257/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1425 :
    (773069977491/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1425, excessTerm i) ∧
      (∑ i ∈ Finset.range 1425, excessTerm i) ≤ (773069977548/1000000000000 : ℝ) := by
  rw [show 1425 = 1400+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1400.1, excess_block_1400.1]
  · linarith only [excess_prefix_1400.2, excess_block_1400.2]

private theorem excess_block_1425 :
    (2429977/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1425+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1425+i)) ≤ (2429978/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1450 :
    (773072407468/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1450, excessTerm i) ∧
      (∑ i ∈ Finset.range 1450, excessTerm i) ≤ (773072407526/1000000000000 : ℝ) := by
  rw [show 1450 = 1425+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1425.1, excess_block_1425.1]
  · linarith only [excess_prefix_1425.2, excess_block_1425.2]

private theorem excess_block_1450 :
    (1881837/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1450+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1450+i)) ≤ (1881838/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1475 :
    (773074289305/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1475, excessTerm i) ∧
      (∑ i ∈ Finset.range 1475, excessTerm i) ≤ (773074289364/1000000000000 : ℝ) := by
  rw [show 1475 = 1450+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1450.1, excess_block_1450.1]
  · linarith only [excess_prefix_1450.2, excess_block_1450.2]

private theorem excess_block_1475 :
    (2709378/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1475+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1475+i)) ≤ (2709379/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1500 :
    (773076998683/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1500, excessTerm i) ∧
      (∑ i ∈ Finset.range 1500, excessTerm i) ≤ (773076998743/1000000000000 : ℝ) := by
  rw [show 1500 = 1475+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1475.1, excess_block_1475.1]
  · linarith only [excess_prefix_1475.2, excess_block_1475.2]

private theorem excess_block_1500 :
    (869692/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1500+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1500+i)) ≤ (869693/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1525 :
    (773077868375/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1525, excessTerm i) ∧
      (∑ i ∈ Finset.range 1525, excessTerm i) ≤ (773077868436/1000000000000 : ℝ) := by
  rw [show 1525 = 1500+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1500.1, excess_block_1500.1]
  · linarith only [excess_prefix_1500.2, excess_block_1500.2]

private theorem excess_block_1525 :
    (1264237/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1525+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1525+i)) ≤ (1264238/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1550 :
    (773079132612/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1550, excessTerm i) ∧
      (∑ i ∈ Finset.range 1550, excessTerm i) ≤ (773079132674/1000000000000 : ℝ) := by
  rw [show 1550 = 1525+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1525.1, excess_block_1525.1]
  · linarith only [excess_prefix_1525.2, excess_block_1525.2]

private theorem excess_block_1550 :
    (1639547/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1550+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1550+i)) ≤ (1639548/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1575 :
    (773080772159/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1575, excessTerm i) ∧
      (∑ i ∈ Finset.range 1575, excessTerm i) ≤ (773080772222/1000000000000 : ℝ) := by
  rw [show 1575 = 1550+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1550.1, excess_block_1550.1]
  · linarith only [excess_prefix_1550.2, excess_block_1550.2]

private theorem excess_block_1575 :
    (1192990/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1575+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1575+i)) ≤ (1192991/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1600 :
    (773081965149/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1600, excessTerm i) ∧
      (∑ i ∈ Finset.range 1600, excessTerm i) ≤ (773081965213/1000000000000 : ℝ) := by
  rw [show 1600 = 1575+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1575.1, excess_block_1575.1]
  · linarith only [excess_prefix_1575.2, excess_block_1575.2]

private theorem excess_block_1600 :
    (2311501/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1600+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1600+i)) ≤ (2311502/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1625 :
    (773084276650/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1625, excessTerm i) ∧
      (∑ i ∈ Finset.range 1625, excessTerm i) ≤ (773084276715/1000000000000 : ℝ) := by
  rw [show 1625 = 1600+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1600.1, excess_block_1600.1]
  · linarith only [excess_prefix_1600.2, excess_block_1600.2]

private theorem excess_block_1625 :
    (751394/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1625+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1625+i)) ≤ (751395/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1650 :
    (773085028044/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1650, excessTerm i) ∧
      (∑ i ∈ Finset.range 1650, excessTerm i) ≤ (773085028110/1000000000000 : ℝ) := by
  rw [show 1650 = 1625+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1625.1, excess_block_1625.1]
  · linarith only [excess_prefix_1625.2, excess_block_1625.2]

private theorem excess_block_1650 :
    (1445520/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1650+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1650+i)) ≤ (1445521/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1675 :
    (773086473564/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1675, excessTerm i) ∧
      (∑ i ∈ Finset.range 1675, excessTerm i) ≤ (773086473631/1000000000000 : ℝ) := by
  rw [show 1675 = 1650+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1650.1, excess_block_1650.1]
  · linarith only [excess_prefix_1650.2, excess_block_1650.2]

private theorem excess_block_1675 :
    (1043176/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1675+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1675+i)) ≤ (1043177/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1700 :
    (773087516740/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1700, excessTerm i) ∧
      (∑ i ∈ Finset.range 1700, excessTerm i) ≤ (773087516808/1000000000000 : ℝ) := by
  rw [show 1700 = 1675+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1675.1, excess_block_1675.1]
  · linarith only [excess_prefix_1675.2, excess_block_1675.2]

private theorem excess_block_1700 :
    (1017450/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1700+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1700+i)) ≤ (1017451/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1725 :
    (773088534190/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1725, excessTerm i) ∧
      (∑ i ∈ Finset.range 1725, excessTerm i) ≤ (773088534259/1000000000000 : ℝ) := by
  rw [show 1725 = 1700+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1700.1, excess_block_1700.1]
  · linarith only [excess_prefix_1700.2, excess_block_1700.2]

private theorem excess_block_1725 :
    (991106/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1725+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1725+i)) ≤ (991107/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1750 :
    (773089525296/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1750, excessTerm i) ∧
      (∑ i ∈ Finset.range 1750, excessTerm i) ≤ (773089525366/1000000000000 : ℝ) := by
  rw [show 1750 = 1725+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1725.1, excess_block_1725.1]
  · linarith only [excess_prefix_1725.2, excess_block_1725.2]

private theorem excess_block_1750 :
    (648981/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1750+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1750+i)) ≤ (648982/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1775 :
    (773090174277/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1775, excessTerm i) ∧
      (∑ i ∈ Finset.range 1775, excessTerm i) ≤ (773090174348/1000000000000 : ℝ) := by
  rw [show 1775 = 1750+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1750.1, excess_block_1750.1]
  · linarith only [excess_prefix_1750.2, excess_block_1750.2]

private theorem excess_block_1775 :
    (1257541/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1775+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1775+i)) ≤ (1257542/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1800 :
    (773091431818/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1800, excessTerm i) ∧
      (∑ i ∈ Finset.range 1800, excessTerm i) ≤ (773091431890/1000000000000 : ℝ) := by
  rw [show 1800 = 1775+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1775.1, excess_block_1775.1]
  · linarith only [excess_prefix_1775.2, excess_block_1775.2]

private theorem excess_block_1800 :
    (914611/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1800+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1800+i)) ≤ (914612/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1825 :
    (773092346429/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1825, excessTerm i) ∧
      (∑ i ∈ Finset.range 1825, excessTerm i) ≤ (773092346502/1000000000000 : ℝ) := by
  rw [show 1825 = 1800+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1800.1, excess_block_1800.1]
  · linarith only [excess_prefix_1800.2, excess_block_1800.2]

private theorem excess_block_1825 :
    (591735/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1825+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1825+i)) ≤ (591736/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1850 :
    (773092938164/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1850, excessTerm i) ∧
      (∑ i ∈ Finset.range 1850, excessTerm i) ≤ (773092938238/1000000000000 : ℝ) := by
  rw [show 1850 = 1825+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1825.1, excess_block_1825.1]
  · linarith only [excess_prefix_1825.2, excess_block_1825.2]

private theorem excess_block_1850 :
    (1146955/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1850+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1850+i)) ≤ (1146956/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1875 :
    (773094085119/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1875, excessTerm i) ∧
      (∑ i ∈ Finset.range 1875, excessTerm i) ≤ (773094085194/1000000000000 : ℝ) := by
  rw [show 1875 = 1850+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1850.1, excess_block_1850.1]
  · linarith only [excess_prefix_1850.2, excess_block_1850.2]

private theorem excess_block_1875 :
    (847767/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1875+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1875+i)) ≤ (847768/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1900 :
    (773094932886/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1900, excessTerm i) ∧
      (∑ i ∈ Finset.range 1900, excessTerm i) ≤ (773094932962/1000000000000 : ℝ) := by
  rw [show 1900 = 1875+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1875.1, excess_block_1875.1]
  · linarith only [excess_prefix_1875.2, excess_block_1875.2]

private theorem excess_block_1900 :
    (825384/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1900+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1900+i)) ≤ (825385/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1925 :
    (773095758270/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1925, excessTerm i) ∧
      (∑ i ∈ Finset.range 1925, excessTerm i) ≤ (773095758347/1000000000000 : ℝ) := by
  rw [show 1925 = 1900+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1900.1, excess_block_1900.1]
  · linarith only [excess_prefix_1900.2, excess_block_1900.2]

private theorem excess_block_1925 :
    (799483/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1925+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1925+i)) ≤ (799484/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1950 :
    (773096557753/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1950, excessTerm i) ∧
      (∑ i ∈ Finset.range 1950, excessTerm i) ≤ (773096557831/1000000000000 : ℝ) := by
  rw [show 1950 = 1925+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1925.1, excess_block_1925.1]
  · linarith only [excess_prefix_1925.2, excess_block_1925.2]

private theorem excess_block_1950 :
    (519869/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1950+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1950+i)) ≤ (519870/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_1975 :
    (773097077622/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 1975, excessTerm i) ∧
      (∑ i ∈ Finset.range 1975, excessTerm i) ≤ (773097077701/1000000000000 : ℝ) := by
  rw [show 1975 = 1950+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1950.1, excess_block_1950.1]
  · linarith only [excess_prefix_1950.2, excess_block_1950.2]

private theorem excess_block_1975 :
    (1262010/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 25, excessTerm (1975+i)) ∧
      (∑ i ∈ Finset.range 25, excessTerm (1975+i)) ≤ (1262011/1000000000000 : ℝ) := by
  norm_num [Finset.sum_range_succ, excessTerm]

private theorem excess_prefix_2000 :
    (773098339632/1000000000000 : ℝ) ≤ (∑ i ∈ Finset.range 2000, excessTerm i) ∧
      (∑ i ∈ Finset.range 2000, excessTerm i) ≤ (773098339712/1000000000000 : ℝ) := by
  rw [show 2000 = 1975+25 from rfl, Finset.sum_range_add]
  constructor
  · linarith only [excess_prefix_1975.1, excess_block_1975.1]
  · linarith only [excess_prefix_1975.2, excess_block_1975.2]
private theorem excessTerm_zero_of_factor {p d : ℕ} (hd : d ∣ p) (h₂ : 2 ≤ d) (hlt : d < p) :
    excessTerm p = 0 :=
  if_neg (Nat.not_prime_of_dvd_of_lt hd h₂ hlt)

private theorem excessTerm_le_block_bound (k r : ℕ) (hk : 2 ≤ k) (hr : 0 < r) :
    excessTerm (6 * k + r) ≤ (1 / (36 * (k : ℝ) * ((k : ℝ) - 1))) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0 : ℝ) < 36 * (k : ℝ) * ((k : ℝ) - 1) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  unfold excessTerm
  split
  · rw [← one_div]
    push_cast
    apply one_div_le_one_div_of_le hp
    have hm := mul_le_mul (show (6 : ℝ) * k ≤ 6 * k + r by linarith)
      (show (6 : ℝ) * (k - 1) ≤ 6 * k + r - 1 by linarith)
      (by linarith : 0 ≤ (6 : ℝ) * (k - 1)) (by linarith : 0 ≤ (6 : ℝ) * k + r)
    linarith only [hm]
  · positivity

private theorem excess_six_block (k : ℕ) (hk : 2 ≤ k) :
    (∑ r ∈ Finset.range 6, excessTerm (6*k + r)) ≤
      (1 / 18 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
  have h0 : excessTerm (6*k) = 0 :=
    excessTerm_zero_of_factor (d := 2) ⟨3*k, by omega⟩ (by decide) (by omega)
  have h2 : excessTerm (6*k+2) = 0 :=
    excessTerm_zero_of_factor (d := 2) ⟨3*k+1, by omega⟩ (by decide) (by omega)
  have h3 : excessTerm (6*k+3) = 0 :=
    excessTerm_zero_of_factor (d := 3) ⟨2*k+1, by omega⟩ (by decide) (by omega)
  have h4 : excessTerm (6*k+4) = 0 :=
    excessTerm_zero_of_factor (d := 2) ⟨3*k+2, by omega⟩ (by decide) (by omega)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := excessTerm_le_block_bound k 1 hk (by decide)
  have h₅ := excessTerm_le_block_bound k 5 hk (by decide)
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, h0, h2, h3, h4, add_zero]
  have he : 1 / (36 * (k : ℝ) * ((k : ℝ) - 1)) +
      1 / (36 * (k : ℝ) * ((k : ℝ) - 1)) =
        (1 / 18 : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    field_simp [(show (k : ℝ) ≠ 0 by linarith), (show (k : ℝ) - 1 ≠ 0 by linarith)]
    <;> ring
  linarith only [h₁, h₅, he]

private theorem excess_prefix_wheel (K : ℕ) (hK : 2 ≤ K) (t : ℕ) :
    (∑ p ∈ Finset.range (6 * (K+t)), excessTerm p) ≤
      (∑ p ∈ Finset.range (6*K), excessTerm p) +
        (1/18 : ℝ) * (1 / ((K : ℝ) - 1) - 1 / (((K+t : ℕ) : ℝ) - 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 6 * (K + (t + 1)) = 6 * (K+t) + 6 by omega, Finset.sum_range_add]
    have hb := excess_six_block (K+t) (by omega)
    push_cast at ih hb ⊢
    have he : ((K : ℝ) + ((t : ℝ) + 1)) - 1 = (K : ℝ) + t := by ring
    rw [he]
    linarith only [ih, hb]

private theorem excess_wheel_tail (K : ℕ) (hK : 2 ≤ K) :
    (∑' p, excessTerm p) ≤
      (∑ p ∈ Finset.range (6*K), excessTerm p) + 1 / (18 * ((K : ℝ) - 1)) := by
  apply Real.tsum_le_of_sum_range_le excess_nonneg
  intro n
  have h₁ := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show n ≤ 6*(K+n) by omega)) (fun p _ _ => excess_nonneg p)
  have h₂ := excess_prefix_wheel K hK n
  have hp : (2 : ℝ) ≤ ((K+n : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ K+n by omega)
  have h₃ : 0 ≤ (1 : ℝ) / (((K+n : ℕ) : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have he : (1/18 : ℝ) * (1 / ((K : ℝ) - 1)) = 1 / (18 * ((K : ℝ) - 1)) := by
    field_simp [(show (K : ℝ) - 1 ≠ 0 by linarith)]
  linarith only [h₁, h₂, h₃, he]



theorem target_bound : B22BigOmegaMinusOmegaAvgBound (16735/100000000) := by
  refine ⟨77309833/100000000, 77326568/100000000, ?_, ?_, ?_⟩
  · change _ ≤ ∑' p, excessTerm p
    push_cast
    exact (by linarith only [excess_prefix_2000.1] :
      (77309833/100000000 : ℝ) ≤ ∑ i ∈ Finset.range 2000, excessTerm i).trans
        (excess_enclosure 2000 (by decide)).1
  · change (∑' p, excessTerm p) ≤ _
    push_cast
    have hh := excess_wheel_tail 333 (by decide)
    have hm := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by decide : 6 * 333 ≤ 2000)) (fun p _ _ => excess_nonneg p)
    norm_num at hh
    linarith only [hh, hm, excess_prefix_2000.2]
  · norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
