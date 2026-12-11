/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pi/b36-piltz-d3-leading-remainder-sup-n200/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Classical

namespace SharpBounds

/-- Finite-Horizon Piltz Ternary Remainder Ratio max_{1≤N≤200} |∑_{n≤N} d₃(n) − ½ N log² N| / (N log(N+2)) ≤ C (`max_{1 <= N <= 200} |D_3(N) - (1/2) * N * (log N)^2| / (N * log(N + 2)) <= C  (1.277568...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N ∧ N ≤ 200 → |((((Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter (fun t => t.1 * t.2.1 * t.2.2 ≤ N)).card : ℝ)) - ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) / 2| ≤ C * ((N : ℝ) * Real.log ((N : ℝ) + 2))

private theorem sumOnes {α : Type*} (s : Finset α) : (∑ _ ∈ s, (1:ℕ)) = s.card := by simp

private abbrev NTuple : ℕ → Type
  | 0 => ℕ
  | k+1 => ℕ × NTuple k

private def box (N : ℕ) : (k : ℕ) → Finset (NTuple k)
  | 0 => (show Finset ℕ from Finset.Icc 1 N)
  | k+1 => Finset.Icc 1 N ×ˢ box N k

private def productTuple : (k : ℕ) → NTuple k → ℕ
  | 0, a => a
  | k+1, a => a.1 * productTuple k a.2

private def countTuples : ℕ → ℕ → ℕ
  | 0, N => N
  | k+1, N => ((List.range' 1 N).map (fun a => countTuples k (N/a))).sum

private theorem count_zero (k : ℕ) : countTuples k 0=0 := by
  cases k <;> simp [countTuples]

private theorem tuple_card (k N X : ℕ) (hX : X ≤ N) :
    ((box N k).filter (fun a => productTuple k a ≤ X)).card = countTuples k X := by
  induction k generalizing X with
  | zero =>
      change ((Finset.Icc 1 N).filter (fun x : ℕ => x ≤ X)).card = X
      have he : (Finset.Icc 1 N).filter (fun x : ℕ => x ≤ X) = Finset.Icc 1 X := by
        ext x
        simp only [Finset.mem_filter,Finset.mem_Icc]
        omega
      simp only [he,Nat.card_Icc,Nat.add_sub_cancel]
  | succ k ih =>
      change ((Finset.Icc 1 N ×ˢ box N k).filter
        (fun a => a.1*productTuple k a.2 ≤ X)).card = _
      rw [← sumOnes,Finset.sum_filter,Finset.sum_product]
      have term (a : ℕ) (ha : a ∈ Finset.Icc 1 N) :
          (∑ b ∈ box N k, if a*productTuple k b ≤ X then 1 else 0) = countTuples k (X/a) := by
        have ha' : 0 < a := (Finset.mem_Icc.mp ha).1
        have hiff (b : NTuple k) : a*productTuple k b ≤ X ↔ productTuple k b ≤ X/a := by
          rw [Nat.le_div_iff_mul_le ha',Nat.mul_comm]
        simp_rw [hiff]
        rw [← Finset.sum_filter,sumOnes]
        have h : X/a ≤ N := (Nat.div_le_self _ _).trans hX
        exact ih (X/a) h
      calc
        _ = ∑ a ∈ Finset.Icc 1 N, countTuples k (X/a) :=
          Finset.sum_congr rfl (fun a ha => term a ha)
        _ = ∑ a ∈ Finset.Icc 1 X, countTuples k (X/a) := by
          symm
          apply Finset.sum_subset (fun a ha => Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp ha).1,(Finset.mem_Icc.mp ha).2.trans hX⟩)
          intro a ha hn
          have ha' := (Finset.mem_Icc.mp ha).1
          have hlt : X < a := by
            by_contra! h
            exact hn (Finset.mem_Icc.mpr ⟨ha',h⟩)
          rw [Nat.div_eq_of_lt hlt,count_zero]
        _ = _ := by
          change (∑ a ∈ Finset.Icc 1 X, countTuples k (X/a)) =
            ((List.range' 1 X).map (fun a => countTuples k (X/a))).sum
          rw [Nat.Icc_eq_range']
          simp


private theorem locked_card (N : ℕ) :
    ((box N 2).filter (fun a => a.1*a.2.1*a.2.2 ≤ N)).card = countTuples 2 N := by
  have he : (box N 2).filter (fun a => a.1*a.2.1*a.2.2 ≤ N) =
      (box N 2).filter (fun a => productTuple 2 a ≤ N) := by
    apply Finset.filter_congr
    intro a _
    simp [productTuple,Nat.mul_assoc]
  rw [he,tuple_card 2 N N le_rfl]

private def scaleLog (n : ℕ) : ℕ := Nat.log 2 n + 1

private def logRatio (n : ℕ) : ℚ := 1 - (n:ℚ)/2^(scaleLog n)

private def logCenter (n : ℕ) : ℚ :=
  (scaleLog n : ℚ)*(6931471805/10000000000) -
    ∑ i ∈ Finset.range 24, (logRatio n)^(i+1) / ((i:ℚ)+1)

private def logLo (n : ℕ) : ℚ :=
  if n=1 then 0 else logCenter n - 1/10000000

private def logHi (n : ℕ) : ℚ := logCenter n+1/10000000

private theorem log_error (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 202) :
    |Real.log (n:ℝ) - (logCenter n : ℝ)| ≤ 1/10000000 := by
  let k := scaleLog n
  let z := (logRatio n : ℝ)
  have hkn : k ≤ 8 := by
    have hp := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    by_contra! h
    have hh : (2:ℕ)^8 ≤ 2^(Nat.log 2 n) :=
      Nat.pow_le_pow_right (by decide) (by dsimp [k,scaleLog] at h; omega)
    norm_num at hh
    omega
  have hkpos : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hk8 : (k:ℝ) ≤ 8 := by exact_mod_cast hkn
  have hb : (n:ℝ) ≤ (2:ℝ)^k := by
    have h := (Nat.lt_pow_succ_log_self (b:=2) (by decide) n).le
    exact_mod_cast h
  have ha : (2:ℝ)^k ≤ 2*(n:ℝ) := by
    have h : (2:ℕ)^k ≤ 2*n := by
      dsimp [k,scaleLog]
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
    exact_mod_cast h
  have hz : z=1-(n:ℝ)/2^k := by
    simp [z,k,logRatio]
  have hpow : 0 < (2:ℝ)^k := by positivity
  have hz0 : 0 ≤ z := by
    rw [hz]
    exact sub_nonneg.mpr ((div_le_one₀ hpow).mpr hb)
  have hz1 : z ≤ 1/2 := by
    rw [hz]
    have hh : (1/2:ℝ) ≤ (n:ℝ)/2^k := (le_div_iff₀ hpow).2 (by linarith only [ha])
    linarith
  let u := ∑ i ∈ Finset.range 24, z^(i+1)/((i:ℝ)+1)
  have ht := Real.abs_log_sub_add_sum_range_le
    (show |z| < 1 by rw [abs_of_nonneg hz0]; linarith) 24
  change |u+Real.log (1-z)| ≤ |z|^25/(1-|z|) at ht
  have hr : |z|^25/(1-|z|) ≤ 1/16777216 := by
    rw [abs_of_nonneg hz0]
    have hp := pow_le_pow_left₀ hz0 hz1 25
    apply (div_le_iff₀ (by linarith : 0<1-z)).2
    norm_num at hp ⊢
    linarith only [hp,hz1]
  have hτ := abs_le.mp (ht.trans hr)
  have hDec : Real.log (n:ℝ) = (k:ℝ)*Real.log 2+Real.log (1-z) := by
    rw [hz,sub_sub_cancel,Real.log_div (by positivity : (n:ℝ) ≠ 0) hpow.ne',
      Real.log_pow]
    ring
  have hC : (logCenter n : ℝ) = (k:ℝ)*(6931471805/10000000000)-u := by
    simp [logCenter,k,z,u,Rat.cast_sum]
  have hPlus :
      (k:ℝ)*Real.log 2 ≤ (k:ℝ)*(6931471805/10000000000)+(8:ℝ)*(3/10000000000) := by
    have h₁ := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hkpos
    have h₂ := mul_le_mul_of_nonneg_right hk8 (by norm_num : (0:ℝ) ≤ 3/10000000000)
    linarith only [h₁,h₂]
  have hMinus :
      (k:ℝ)*(6931471805/10000000000)-(8:ℝ)*(3/10000000000) ≤ (k:ℝ)*Real.log 2 := by
    have h₁ := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hkpos
    have h₂ := mul_le_mul_of_nonneg_right hk8 (by norm_num : (0:ℝ) ≤ 3/10000000000)
    linarith only [h₁,h₂]
  rw [hDec,hC,abs_le]
  constructor <;> linarith only [hτ.1,hτ.2,hPlus,hMinus]

private theorem log_bounds (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 202) :
    (logLo n : ℝ) ≤ Real.log (n:ℝ) ∧ Real.log (n:ℝ) ≤ (logHi n : ℝ) := by
  have h := abs_le.mp (log_error n hn hu)
  constructor
  · by_cases he : n=1
    · subst n
      simp [logLo]
    · simp [logLo,he]
      linarith only [h.1]
  · simp [logHi]
    linarith only [h.2]

private def remainderOK (n : ℕ) : Bool := decide (
  0 ≤ logLo n ∧
  (countTuples 2 n : ℚ) - (n:ℚ)*(logLo n)^2/2 ≤
    (19962/15625)*(n:ℚ)*logLo (n+2) ∧
  (n:ℚ)*(logHi n)^2/2 - (countTuples 2 n : ℚ) ≤
    (19962/15625)*(n:ℚ)*logLo (n+2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem remainder_certificate : (List.range' 1 200).all remainderOK = true := by
  decide +kernel

theorem target_bound : target_pred (19962/15625) := by
  intro N h
  obtain ⟨hN₁,hN₂⟩ := h
  change |(((box N 2).filter (fun a => a.1*a.2.1*a.2.2 ≤ N)).card:ℝ) -
    ((N:ℝ)*(Real.log (N:ℝ))^2)/2| ≤ (19962/15625)*((N:ℝ)*Real.log ((N:ℝ)+2))
  rw [locked_card]
  have hm : N ∈ List.range' 1 200 := by
    apply List.mem_toFinset.mp
    rw [List.toFinset_range'_1_1]
    exact Finset.mem_Icc.mpr ⟨hN₁,hN₂⟩
  have hcert := List.all_eq_true.mp remainder_certificate N hm
  unfold remainderOK at hcert
  obtain ⟨h₀,h₁,h₂⟩ := of_decide_eq_true hcert
  have h₀' : 0 ≤ (logLo N : ℝ) := by exact_mod_cast h₀
  have h₁' : (countTuples 2 N : ℝ) - (N:ℝ)*(logLo N:ℝ)^2/2 ≤
      (19962/15625)*(N:ℝ)*(logLo (N+2):ℝ) := by
    have hc := (Rat.cast_le (K:=ℝ)).2 h₁
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,
      Rat.cast_ofNat] using hc
  have h₂' : (N:ℝ)*(logHi N:ℝ)^2/2 - (countTuples 2 N : ℝ) ≤
      (19962/15625)*(N:ℝ)*(logLo (N+2):ℝ) := by
    have hc := (Rat.cast_le (K:=ℝ)).2 h₂
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,
      Rat.cast_ofNat] using hc
  have hlog := log_bounds N hN₁ (by omega)
  have hright := (log_bounds (N+2) (by omega) (by omega)).1
  push_cast at hright
  have hA := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀' hlog.1 2) (Nat.cast_nonneg N)
  have hB := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hN₁)) hlog.2 2) (Nat.cast_nonneg N)
  have hR := mul_le_mul_of_nonneg_left hright
    (by positivity : 0 ≤ (19962/15625:ℝ)*(N:ℝ))
  rw [abs_le]
  constructor <;> nlinarith only [hA,hB,hR,h₁',h₂']

theorem coefficient_floor (C : ℝ) (h : target_pred C) : (1277567/1000000:ℝ) ≤ C := by
  have h4 := h 4 (by decide)
  norm_num only [Nat.cast_ofNat,show (4:ℝ)+2=6 by norm_num] at h4
  change |(((box 4 2).filter (fun a => a.1*a.2.1*a.2.2 ≤ 4)).card:ℝ) -
    ((4:ℝ)*(Real.log 4)^2)/2| ≤ C*((4:ℝ)*Real.log 6) at h4
  have hc : countTuples 2 4 = 13 := by decide +kernel
  rw [locked_card,hc] at h4
  have h₁ := (log_bounds 4 (by decide) (by decide)).2
  have h₂ := (log_bounds 6 (by decide) (by decide)).2
  have hsq := pow_le_pow_left₀ (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)) h₁ 2
  have hr := mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ (1277567/1000000)*4)
  have hRat : (1277567/1000000:ℚ)*4*logHi 6 ≤ 13-4*(logHi 4)^2/2 := by
    decide +kernel
  have hReal : (1277567/1000000:ℝ)*4*(logHi 6:ℝ) ≤ 13-4*(logHi 4:ℝ)^2/2 := by
    have hc' := (Rat.cast_le (K:=ℝ)).2 hRat
    simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] using hc'
  have hA : (13:ℝ) - 4*(Real.log 4)^2/2 ≤ C*(4*Real.log 6) :=
    (le_abs_self _).trans (by exact_mod_cast h4)
  have hmul : (1277567/1000000:ℝ)*(4*Real.log 6) ≤ C*(4*Real.log 6) := by
    linarith only [hsq,hr,hReal,hA]
  exact le_of_mul_le_mul_right hmul (by positivity)

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
