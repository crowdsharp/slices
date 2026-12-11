import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B21AlladiGrinsteadConstWidthBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B21AlladiGrinsteadConstWidthBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/al/b21-alladi-grinstead-const-width/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Alladi–Grinstead constant
    `exp(∑_{n ≥ 2} (ζ(n) - 1)/n - 1)` lies in `[a, b]` with `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B21AlladiGrinsteadConstWidthBound (W : ℝ) : Prop :=
  let cAG : ℝ := Real.exp ((∑' k : ℕ, ((∑' m : ℕ, ((m + 2 : ℝ) ^ (k + 2))⁻¹) / (k + 2 : ℝ))) - 1)
  ∃ (lo hi : ℚ), (lo : ℝ) ≤ cAG ∧ cAG ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

private theorem log_bracket_of_series (q l u : ℝ) (hq : 1 ≤ q)
    (hlo : l ≤ 2*∑ j ∈ Finset.range 16, ((q-1)/(q+1))^(2*j+1)/(2*j+1))
    (hhi : 2*((∑ j ∈ Finset.range 16, ((q-1)/(q+1))^(2*j+1)/(2*j+1)) +
      ((q-1)/(q+1))^33/(1-((q-1)/(q+1))^2)) ≤ u) :
    l ≤ Real.log q ∧ Real.log q ≤ u := by
  let z := (q-1)/(q+1)
  have hden : 0 < q+1 := by linarith
  have h0 : 0 ≤ z := div_nonneg (by linarith) hden.le
  have h1 : z < 1 := (div_lt_iff₀ hden).2 (by linarith)
  have heq : (1+z)/(1-z) = q := by
    have hj : 1-z ≠ 0 := by linarith
    apply (div_eq_iff hj).2
    dsimp only [z]
    field_simp [hden.ne']
    ring
  have hl := Real.sum_range_le_log_div h0 h1 16
  have hu := Real.log_div_le_sum_range_add h0 h1 16
  rw [heq] at hl hu
  constructor <;> linarith only [hl, hu, hlo, hhi]

private theorem log_two_bounds : (0.693147180559945 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (0.693147180559946 : ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])


private def portHarmonicScaled : ℕ → ℕ
  | 0 => 0
  | n+1 => portHarmonicScaled n + 10000000000/(n+1)

private theorem portHarmonicBounds (n : ℕ) :
  (portHarmonicScaled n : ℝ)/10000000000 ≤ (harmonic n : ℝ) ∧
    (harmonic n : ℝ) ≤ ((portHarmonicScaled n:ℝ)+(n:ℝ))/10000000000 := by
  induction n with
  | zero => norm_num [portHarmonicScaled,harmonic_zero]
  | succ n ih =>
    have hp : 0 < (n:ℝ)+1 := by positivity
    have h₁ := Nat.div_mul_le_self 10000000000 (n+1)
    have h₂ := Nat.lt_mul_div_succ 10000000000 (Nat.succ_pos n)
    have hl : (((10000000000/(n+1) : ℕ):ℝ)/10000000000) ≤ ((n:ℝ)+1)⁻¹ := by
      rw [inv_eq_one_div]
      apply (div_le_div_iff₀ (by norm_num) hp).2
      exact_mod_cast (show (10000000000/(n+1))*(n+1) ≤ 1*10000000000 by simpa using h₁)
    have hu : ((n:ℝ)+1)⁻¹ ≤ (((10000000000/(n+1):ℕ):ℝ)+1)/10000000000 := by
      rw [inv_eq_one_div]
      apply (div_le_div_iff₀ hp (by norm_num)).2
      exact_mod_cast (show 1*10000000000 ≤ (10000000000/(n+1)+1)*(n+1) by
        simpa only [one_mul,mul_comm] using h₂.le)
    simp only [portHarmonicScaled, Nat.cast_add,Nat.cast_one,harmonic_succ,Rat.cast_add,
      Rat.cast_inv,Rat.cast_natCast, Nat.cast_succ]
    have ihl := ih.1
    have ihu := ih.2
    constructor <;> linarith only [ihl,ihu,hl,hu]


open Filter
open scoped Topology

private noncomputable def agTerm (m k : ℕ) : ℝ :=
  (((m:ℝ)+2)^(k+2))⁻¹ / ((k:ℝ)+2)

private noncomputable def agRow (m : ℕ) : ℝ :=
  -Real.log (1-((m:ℝ)+2)⁻¹) - ((m:ℝ)+2)⁻¹

private theorem agTerm_nonneg (m k : ℕ) : 0 ≤ agTerm m k := by
  unfold agTerm
  positivity

private theorem ag_row_sum (m : ℕ) : HasSum (agTerm m) (agRow m) := by
  let q := ((m:ℝ)+2)⁻¹
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := by
    unfold q
    rw [inv_eq_one_div,div_lt_iff₀ (by positivity)]
    linarith only [show (0:ℝ) ≤ m from Nat.cast_nonneg _]
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hq₀])
  have h' := (hasSum_nat_add_iff' 1).mpr h
  unfold agRow
  convert h' using 1
  · funext k
    simp only [agTerm,q,inv_pow,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
  · simp only [q,Finset.sum_range_one,Nat.cast_zero,zero_add,pow_one,div_one]

private theorem ag_row_diff (m : ℕ) :
    agRow m = Real.eulerMascheroniSeq' (m+1) - Real.eulerMascheroniSeq' (m+2) := by
  have hp : 0 < (m:ℝ)+2 := by positivity
  have hp' : 0 < (m:ℝ)+1 := by positivity
  have he : (1:ℝ)-((m:ℝ)+2)⁻¹ = ((m:ℝ)+1)/((m:ℝ)+2) := by
    field_simp
    ring
  have hH : (harmonic (m+2):ℝ) = (harmonic (m+1):ℝ)+(((m:ℝ)+2))⁻¹ := by
    rw [show m+2 = (m+1)+1 by omega,harmonic_succ]
    push_cast
    ring
  unfold agRow
  rw [he,Real.log_div hp'.ne' hp.ne']
  simp only [Real.eulerMascheroniSeq',show m+1≠0 by omega,show m+2≠0 by omega,
    ite_false,hH,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

private theorem ag_rows_sum : HasSum agRow (1-Real.eulerMascheroniConstant) := by
  have hnn (m : ℕ) : 0 ≤ agRow m := by
    rw [← (ag_row_sum m).tsum_eq]
    exact tsum_nonneg (agTerm_nonneg m)
  apply (hasSum_iff_tendsto_nat_of_nonneg hnn _).2
  have he (n : ℕ) : (∑ m ∈ Finset.range n, agRow m) = 1-Real.eulerMascheroniSeq' (n+1) := by
    have hneg : (∑ m ∈ Finset.range n, agRow m) =
        -(∑ m ∈ Finset.range n, (Real.eulerMascheroniSeq' (m+2)-Real.eulerMascheroniSeq' (m+1))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [ag_row_diff,neg_sub]
    rw [hneg]
    rw [show (∑ m ∈ Finset.range n, (Real.eulerMascheroniSeq' (m+2)-Real.eulerMascheroniSeq' (m+1))) =
      Real.eulerMascheroniSeq' (n+1)-Real.eulerMascheroniSeq' 1 from
        Finset.sum_range_sub (fun k => Real.eulerMascheroniSeq' (k+1)) n]
    rw [Real.eulerMascheroniSeq'_one]
    ring
  simp_rw [he]
  exact tendsto_const_nhds.sub (Real.tendsto_eulerMascheroniSeq'.comp (tendsto_add_atTop_nat 1))

private theorem ag_total :
    (∑' k : ℕ, (∑' m : ℕ, (((m:ℝ)+2)^(k+2))⁻¹)/((k:ℝ)+2)) =
      1-Real.eulerMascheroniConstant := by
  have hsum : Summable (Function.uncurry agTerm) := by
    apply (summable_prod_of_nonneg (f:=Function.uncurry agTerm) (fun p => agTerm_nonneg p.1 p.2)).2
    refine ⟨fun m => (ag_row_sum m).summable,?_⟩
    simpa only [Function.uncurry_apply_pair,(ag_row_sum _).tsum_eq] using ag_rows_sum.summable
  calc
    _ = ∑' k, ∑' m, agTerm m k := by simp only [agTerm,tsum_div_const]
    _ = ∑' m, ∑' k, agTerm m k := hsum.tsum_comm
    _ = _ := by simp_rw [(ag_row_sum _).tsum_eq]; exact ag_rows_sum.tsum_eq

set_option maxRecDepth 8192 in
private theorem gamma_bracket : (0.576727:ℝ) ≤ Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant ≤ 0.577705 := by
  have hH := portHarmonicBounds 1024
  rw [show portHarmonicScaled 1024 = 75091756223 by rfl] at hH
  have h₁ := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 1024).le
  have h₂ := (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 1024).le
  have hL : Real.log 1024 = 10*Real.log 2 := by
    rw [show (1024:ℝ)=2^10 by norm_num,Real.log_pow]
    norm_num
  have hL' : Real.log 1025 ≤ 10*Real.log 2+1/1024 := by
    have haux := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1025/1024)
    rw [Real.log_div (by norm_num) (by norm_num),hL] at haux
    linarith only [haux]
  simp only [Real.eulerMascheroniSeq,Nat.cast_ofNat,show (1024:ℝ)+1=1025 by norm_num] at h₁
  simp only [Real.eulerMascheroniSeq',show (1024:ℕ)≠0 by decide,ite_false,Nat.cast_ofNat] at h₂
  rw [hL] at h₂
  norm_num only [Nat.cast_ofNat] at hH
  constructor
  · linarith only [h₁,hH.1,hL',log_two_bounds.2]
  · linarith only [h₂,hH.2,log_two_bounds.1]

private theorem ag_bracket : (0.56118:ℝ) ≤ Real.exp (-Real.eulerMascheroniConstant) ∧
    Real.exp (-Real.eulerMascheroniConstant) ≤ 0.56175 := by
  have hL := Real.exp_bound (x:=(-0.577705:ℝ)) (n:=12) (by norm_num) (by decide)
  have hU := Real.exp_bound (x:=(-0.576727:ℝ)) (n:=12) (by norm_num) (by decide)
  rw [abs_le] at hL hU
  norm_num [Finset.sum_range_succ,Nat.factorial] at hL hU
  have hLeft := Real.exp_le_exp.mpr (show (-0.577705:ℝ) ≤ -Real.eulerMascheroniConstant by linarith only [gamma_bracket.2])
  have hRight := Real.exp_le_exp.mpr (show -Real.eulerMascheroniConstant ≤ (-0.576727:ℝ) by linarith only [gamma_bracket.1])
  constructor
  · linarith only [hLeft,hL.1]
  · linarith only [hRight,hU.2]

theorem target_bound : B21AlladiGrinsteadConstWidthBound (57/100000) := by
  unfold B21AlladiGrinsteadConstWidthBound
  dsimp only
  rw [ag_total,show (1:ℝ)-Real.eulerMascheroniConstant-1 = -Real.eulerMascheroniConstant by ring]
  refine ⟨56118/100000,56175/100000,?_,?_,?_⟩
  · convert ag_bracket.1 using 1 <;> norm_num
  · convert ag_bracket.2 using 1 <;> norm_num
  · norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
