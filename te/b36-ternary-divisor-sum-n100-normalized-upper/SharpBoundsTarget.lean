import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- @donor: rational-scaled-log-enclosure | Two-sided rational bounds for logarithms via the atanh series and powers of two. -/
section CrowdSharpDonor
namespace CrowdSharpRationalLog

/-- The first `terms` terms of the atanh expansion of the logarithm. -/
def lower (q : ℚ) (terms : ℕ) : ℚ :=
  2 * ∑ i ∈ Finset.range terms, ((q - 1) / (q + 1)) ^ (2 * i + 1) / (2 * i + 1 : ℕ)

/-- The lower sum plus a geometric majorant of the remaining terms. -/
def upper (q : ℚ) (terms : ℕ) : ℚ :=
  lower q terms + 2 * ((q - 1) / (q + 1)) ^ (2 * terms + 1) /
    (1 - ((q - 1) / (q + 1)) ^ 2)

private theorem transform {q : ℚ} (hq : 1 ≤ q) :
    let z : ℝ := ((q : ℝ) - 1) / ((q : ℝ) + 1)
    0 ≤ z ∧ z < 1 ∧ (1 + z) / (1 - z) = (q : ℝ) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  refine ⟨div_nonneg (by linarith) hden.le, (div_lt_one hden).2 (by linarith), ?_⟩
  field_simp
  ring

theorem lower_le_log {q : ℚ} (hq : 1 ≤ q) (terms : ℕ) :
    (lower q terms : ℝ) ≤ Real.log (q : ℝ) := by
  obtain ⟨hz₀, hz₁, ratio⟩ := transform hq
  have h := Real.sum_range_le_log_div hz₀ hz₁ terms
  rw [ratio] at h
  unfold lower
  push_cast
  linarith only [h]

theorem log_le_upper {q : ℚ} (hq : 1 ≤ q) (terms : ℕ) :
    Real.log (q : ℝ) ≤ (upper q terms : ℝ) := by
  obtain ⟨hz₀, hz₁, ratio⟩ := transform hq
  have h := Real.log_div_le_sum_range_add hz₀ hz₁ terms
  rw [ratio] at h
  unfold upper lower
  push_cast
  rw [mul_div_assoc]
  linarith only [h]

theorem scaled_bounds (k terms : ℕ) {q lo hi : ℚ} (hq : 1 ≤ q)
    (hlo : lo ≤ k * lower 2 terms + lower q terms)
    (hhi : k * upper 2 terms + upper q terms ≤ hi) :
    (lo : ℝ) ≤ Real.log ((2 : ℝ) ^ k * q) ∧ Real.log ((2 : ℝ) ^ k * q) ≤ hi := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) hq)
  rw [Real.log_mul (by positivity) hq₀.ne', Real.log_pow]
  have hlo' := (Rat.cast_le (K := ℝ)).2 hlo
  have hhi' := (Rat.cast_le (K := ℝ)).2 hhi
  push_cast at hlo' hhi'
  have h₂ : (1 : ℚ) ≤ 2 := by norm_num
  exact ⟨hlo'.trans (add_le_add
      (mul_le_mul_of_nonneg_left (lower_le_log h₂ terms) (Nat.cast_nonneg k))
      (lower_le_log hq terms)),
    (add_le_add (mul_le_mul_of_nonneg_left (log_le_upper h₂ terms) (Nat.cast_nonneg k))
      (log_le_upper hq terms)).trans hhi'⟩

example : (0.69314718055994 : ℝ) ≤ Real.log 2 := by
  have h : (69314718055994 / 10^14 : ℚ) ≤ lower 2 18 := by decide +kernel
  have h' := ((Rat.cast_le (K := ℝ)).2 h).trans
    (lower_le_log (by norm_num : (1 : ℚ) ≤ 2) 18)
  norm_num at h' ⊢
  exact h'

end CrowdSharpRationalLog
end CrowdSharpDonor
/- @end_donor -/

/- @donor: power-logarithm-normalization | Normalizes exact positive-data bounds by powers of log using symbolic powers of 2 and 5. -/
section CrowdSharpDonor
namespace CrowdSharpLogNormalization

theorem log_two_five_lower (i j : ℕ) :
    (i : ℝ) * 0.6931471803 + (j : ℝ) * 1.6094379123 ≤
      Real.log ((2 : ℝ)^i * (5 : ℝ)^j) := by
  have h2 : (2 : ℝ)^i ≠ 0 := pow_ne_zero _ (by norm_num)
  have h5 : (5 : ℝ)^j ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [Real.log_mul h2 h5, Real.log_pow, Real.log_pow]
  exact add_le_add
    (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg i))
    (mul_le_mul_of_nonneg_left Real.log_five_gt_d9.le (Nat.cast_nonneg j))

theorem powerLogBound (count C x lower : ℝ) (k : ℕ)
    (hc : 0 ≤ C) (hx : 0 ≤ x) (hl : 0 ≤ lower) (hlog : lower ≤ Real.log x)
    (h : count ≤ C * (x * lower^k)) : count ≤ C * (x * (Real.log x)^k) :=
  h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlog k) hx) hc)

example : (4.605170185 : ℝ) ≤ Real.log 100 := by
  have h := log_two_five_lower 2 2
  norm_num at h ⊢
  linarith only [h]

end CrowdSharpLogNormalization
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/te/b36-ternary-divisor-sum-n100-normalized-upper/ (exclude .lake/) -/



open Classical

namespace SharpBounds

/-- Normalized Ternary Divisor Sum (∑_{n≤100} d₃(n)) / (100 (log 100)²) ≤ C (`(sum_{n=1}^{100} d_3(n)) / (100 * (log 100)^2) <= C  (1471 / (100 * (log 100)^2) = 0.6936195...)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 100 ×ˢ (Finset.Icc 1 100 ×ˢ Finset.Icc 1 100)).filter (fun t => t.1 * t.2.1 * t.2.2 ≤ 100)).card : ℝ)) ≤ C * (100 * (Real.log 100) ^ 2)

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
    exact Finset.filter_congr (fun a _ => by simp [productTuple, Nat.mul_assoc])
  rw [he,tuple_card 2 N N le_rfl]

theorem target_bound : target_pred (0.693619515761) := by
  change (((box 100 2).filter (fun a => a.1*a.2.1*a.2.2 ≤ 100)).card:ℝ) ≤ _
  have hc : countTuples 2 100 = 1471 := by decide +kernel
  rw [locked_card, hc]
  have hl : ((4.60517018598808 : ℝ)) ≤ Real.log 100 := by
    have h := (CrowdSharpRationalLog.scaled_bounds 6 20
      (q := 25/16) (lo := 4.60517018598808) (hi := 4.60517018598810)
      (by norm_num) (by decide +kernel) (by decide +kernel)).1
    convert h using 1 <;> norm_num
  exact CrowdSharpLogNormalization.powerLogBound _ _ 100 4.60517018598808 2
    (by norm_num) (by norm_num) (by norm_num) hl (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
