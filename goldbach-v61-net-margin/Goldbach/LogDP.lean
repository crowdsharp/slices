import Goldbach.FixedPoint
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Outward-rounded log-bin convolution. All finite lists of valid factors
are covered, not just sampled primes. Arithmetic identification with the
paper's divisor sum and the imperative array implementation remain separate.
-/
open scoped BigOperators
namespace Goldbach
namespace LogDP

structure Factor where
  shift : ℕ
  num : ℤ
  den : ℤ

def Valid (f : Factor) : Prop := 0 ≤ f.num ∧ 0 < f.den
noncomputable def coeff (f : Factor) : ℝ := (f.num : ℝ) / (f.den : ℝ)

noncomputable def exactStep (f : Factor) (A : ℕ → ℝ) (b : ℕ) : ℝ :=
  A b + if f.shift ≤ b then coeff f * A (b-f.shift) else 0

def lowerStep (f : Factor) (A : ℕ → ℤ) (b : ℕ) : ℤ :=
  A b + if f.shift ≤ b then f.num * A (b-f.shift) / f.den else 0

def upperStep (f : Factor) (A : ℕ → ℤ) (b : ℕ) : ℤ :=
  A b + if f.shift ≤ b then FixedPoint.ceilDiv (f.num * A (b-f.shift)) f.den else 0

theorem floor_update_lower (s : ℤ) {f : Factor} (hf : Valid f) {a : ℤ} {x : ℝ}
    (ha : (a : ℝ) ≤ (s : ℝ)*x) :
    ((f.num*a/f.den : ℤ) : ℝ) ≤ (s : ℝ)*(coeff f*x) := by
  have hn : (0 : ℝ) ≤ f.num := by exact_mod_cast hf.1
  have hd : (0 : ℝ) < f.den := by exact_mod_cast hf.2
  calc
    ((f.num*a/f.den : ℤ) : ℝ) ≤ ((f.num*a : ℤ) : ℝ)/(f.den : ℝ) :=
      FixedPoint.floorDiv_le _ hf.2
    _ ≤ ((f.num : ℝ)*((s : ℝ)*x))/(f.den : ℝ) := by
      push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hn) hd.le
    _ = (s : ℝ)*(coeff f*x) := by unfold coeff; ring

theorem ceil_update_upper (s : ℤ) {f : Factor} (hf : Valid f) {a : ℤ} {x : ℝ}
    (ha : (s : ℝ)*x ≤ (a : ℝ)) :
    (s : ℝ)*(coeff f*x) ≤ (FixedPoint.ceilDiv (f.num*a) f.den : ℝ) := by
  have hn : (0 : ℝ) ≤ f.num := by exact_mod_cast hf.1
  have hd : (0 : ℝ) < f.den := by exact_mod_cast hf.2
  calc
    (s : ℝ)*(coeff f*x) = ((f.num : ℝ)*((s : ℝ)*x))/(f.den : ℝ) := by
      unfold coeff; ring
    _ ≤ ((f.num*a : ℤ) : ℝ)/(f.den : ℝ) := by
      push_cast
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha hn) hd.le
    _ ≤ (FixedPoint.ceilDiv (f.num*a) f.den : ℝ) := FixedPoint.le_ceilDiv _ hf.2

theorem lowerStep_sound (s : ℤ) {f : Factor} (hf : Valid f)
    {A : ℕ → ℤ} {E : ℕ → ℝ} (hA : ∀ b, (A b : ℝ) ≤ (s : ℝ)*E b) (b : ℕ) :
    (lowerStep f A b : ℝ) ≤ (s : ℝ)*exactStep f E b := by
  by_cases hb : f.shift ≤ b
  · simp only [lowerStep, exactStep, hb, if_true, Int.cast_add]
    have h := floor_update_lower s hf (hA (b-f.shift))
    nlinarith [hA b]
  · simpa [lowerStep, exactStep, hb] using hA b

theorem upperStep_sound (s : ℤ) {f : Factor} (hf : Valid f)
    {A : ℕ → ℤ} {E : ℕ → ℝ} (hA : ∀ b, (s : ℝ)*E b ≤ (A b : ℝ)) (b : ℕ) :
    (s : ℝ)*exactStep f E b ≤ (upperStep f A b : ℝ) := by
  by_cases hb : f.shift ≤ b
  · simp only [upperStep, exactStep, hb, if_true, Int.cast_add]
    have h := ceil_update_upper s hf (hA (b-f.shift))
    nlinarith [hA b]
  · simpa [upperStep, exactStep, hb] using hA b

noncomputable def exactBins : List Factor → ℕ → ℝ
  | [], b => if b=0 then 1 else 0
  | f::fs, b => exactStep f (exactBins fs) b

def lowerBins (s : ℤ) : List Factor → ℕ → ℤ
  | [], b => if b=0 then s else 0
  | f::fs, b => lowerStep f (lowerBins s fs) b

def upperBins (s : ℤ) : List Factor → ℕ → ℤ
  | [], b => if b=0 then s else 0
  | f::fs, b => upperStep f (upperBins s fs) b

theorem bins_sandwich (s : ℤ) (fs : List Factor) (hf : ∀ f ∈ fs, Valid f) :
    ∀ b, (lowerBins s fs b : ℝ) ≤ (s : ℝ)*exactBins fs b ∧
      (s : ℝ)*exactBins fs b ≤ (upperBins s fs b : ℝ) := by
  induction fs with
  | nil => intro b; by_cases hb : b=0 <;> simp [lowerBins, upperBins, exactBins, hb]
  | cons f fs ih =>
    have hf0 := hf f (by simp)
    have hfs : ∀ f ∈ fs, Valid f := fun g hg => hf g (by simp [hg])
    intro b
    exact ⟨lowerStep_sound s hf0 (fun k => (ih hfs k).1) b,
      upperStep_sound s hf0 (fun k => (ih hfs k).2) b⟩

/-- Prefix extraction preserves the complete induction invariant. -/
theorem prefix_sandwich (s : ℤ) (fs : List Factor) (hf : ∀ f ∈ fs, Valid f) (B : ℕ) :
    ((∑ b ∈ Finset.range (B+1), lowerBins s fs b : ℤ) : ℝ) ≤
      (s : ℝ)*(∑ b ∈ Finset.range (B+1), exactBins fs b) ∧
    (s : ℝ)*(∑ b ∈ Finset.range (B+1), exactBins fs b) ≤
      ((∑ b ∈ Finset.range (B+1), upperBins s fs b : ℤ) : ℝ) := by
  push_cast
  rw [Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun b _ => (bins_sandwich s fs hf b).1),
    Finset.sum_le_sum (fun b _ => (bins_sandwich s fs hf b).2)⟩

theorem J_factor_valid {p : ℕ} (hp : 2 < p) (k : ℕ) :
    Valid ⟨k, 2, (p : ℤ)-2⟩ := by
  constructor
  · norm_num
  · dsimp; omega

theorem Q_factor_valid {p : ℕ} (hp : 2 < p) (k : ℕ) :
    Valid ⟨k, 2*((p : ℤ)+1), (p : ℤ)-2⟩ := by
  constructor
  · dsimp; omega
  · dsimp; omega

/-- The descending array order reads an entry strictly below the updated cell. -/
theorem source_index_lt {b k : ℕ} (hk : 0 < k) (hkb : k ≤ b) : b-k < b := by omega

/-- Ceiling log bins imply the product cutoff, for every finite support. -/
theorem lower_log_projection (d : Finset ℕ) (k : ℕ → ℕ) {δ W : ℝ} {B : ℕ}
    (hδ : 0 ≤ δ) (hW : 0 < W) (hp : ∀ p ∈ d, 0 < p)
    (hk : ∀ p ∈ d, Real.log (p : ℝ) ≤ δ*(k p : ℝ))
    (hb : ∑ p ∈ d, k p ≤ B) (hB : δ*(B : ℝ) ≤ Real.log W) :
    (∏ p ∈ d, (p : ℝ)) ≤ W := by
  have hprod : (0 : ℝ) < ∏ p ∈ d, (p : ℝ) :=
    Finset.prod_pos (fun p hp' => by exact_mod_cast hp p hp')
  apply (Real.log_le_log_iff hprod hW).mp
  rw [Real.log_prod d _ (fun p hp' => ne_of_gt (by exact_mod_cast hp p hp'))]
  calc
    (∑ p ∈ d, Real.log (p : ℝ)) ≤ ∑ p ∈ d, δ*(k p : ℝ) :=
      Finset.sum_le_sum hk
    _ = δ*((∑ p ∈ d, k p : ℕ) : ℝ) := by rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ δ*(B : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hb) hδ
    _ ≤ Real.log W := hB

/-- Floor log bins include every admissible product. -/
theorem upper_log_projection (d : Finset ℕ) (k : ℕ → ℕ) {δ W : ℝ} {B : ℕ}
    (hδ : 0 < δ) (hp : ∀ p ∈ d, 0 < p)
    (hk : ∀ p ∈ d, δ*(k p : ℝ) ≤ Real.log (p : ℝ))
    (hprod : (∏ p ∈ d, (p : ℝ)) ≤ W) (hB : Real.log W ≤ δ*(B : ℝ)) :
    ∑ p ∈ d, k p ≤ B := by
  have hprod0 : (0 : ℝ) < ∏ p ∈ d, (p : ℝ) :=
    Finset.prod_pos (fun p hp' => by exact_mod_cast hp p hp')
  have hlog : Real.log (∏ p ∈ d, (p : ℝ)) ≤ Real.log W :=
    Real.log_le_log hprod0 hprod
  have ht : δ*((∑ p ∈ d, k p : ℕ) : ℝ) ≤ δ*(B : ℝ) := by
    calc
      δ*((∑ p ∈ d, k p : ℕ) : ℝ) = ∑ p ∈ d, δ*(k p : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
      _ ≤ ∑ p ∈ d, Real.log (p : ℝ) := Finset.sum_le_sum hk
      _ = Real.log (∏ p ∈ d, (p : ℝ)) :=
        (Real.log_prod d _ (fun p hp' => ne_of_gt (by exact_mod_cast hp p hp'))).symm
      _ ≤ Real.log W := hlog
      _ ≤ δ*(B : ℝ) := hB
  exact_mod_cast (mul_le_mul_left hδ).mp ht

end LogDP
end Goldbach
