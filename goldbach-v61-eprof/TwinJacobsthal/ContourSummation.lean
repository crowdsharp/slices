import TwinJacobsthal.ContourConvolution
import Mathlib.Data.Real.Archimedean

open scoped BigOperators
open ArithmeticFunction

namespace TwinJacobsthal
noncomputable section

/-- Positive integers strictly below a real cutoff, so integer endpoints are excluded. -/
def contourBelow (x : ℝ) : Finset ℕ := (Finset.range ⌈x⌉₊).filter (0<·)

theorem mem_contourBelow {n : ℕ} {x : ℝ} :
    n∈contourBelow x ↔ 0<n ∧ (n:ℝ)<x := by
  simp only [contourBelow,Finset.mem_filter,Finset.mem_range,Nat.lt_ceil]
  exact and_comm

def contourSum (f : ArithmeticFunction ℝ) (x : ℝ) : ℝ :=
  ∑ n∈contourBelow x,f n

def contourPairs (x : ℝ) : Finset (ℕ×ℕ) :=
  ((contourBelow x)×ˢ(contourBelow x)).filter (fun a => (a.1*a.2:ℕ)<x)

theorem mem_contourPairs {a : ℕ×ℕ} {x : ℝ} :
    a∈contourPairs x ↔ 0<a.1 ∧ 0<a.2 ∧ (a.1*a.2:ℕ)<x := by
  simp only [contourPairs,Finset.mem_filter,Finset.mem_product,mem_contourBelow]
  constructor
  · rintro ⟨⟨⟨ha,_⟩,⟨hb,_⟩⟩,h⟩; exact ⟨ha,hb,h⟩
  · rintro ⟨ha,hb,h⟩
    have hle1 : a.1≤a.1*a.2 := Nat.le_mul_of_pos_right _ hb
    have hle2 : a.2≤a.1*a.2 := Nat.le_mul_of_pos_left _ ha
    exact ⟨⟨⟨ha,lt_of_le_of_lt (by exact_mod_cast hle1) h⟩,
      ⟨hb,lt_of_le_of_lt (by exact_mod_cast hle2) h⟩⟩,h⟩

theorem contourPairs_fiber {x : ℝ} {n : ℕ} (hn : n∈contourBelow x) :
    (contourPairs x).filter (fun a => a.1*a.2=n)=n.divisorsAntidiagonal := by
  ext a
  simp only [Finset.mem_filter,mem_contourPairs,Nat.mem_divisorsAntidiagonal]
  have hn' := mem_contourBelow.mp hn
  constructor
  · rintro ⟨⟨_,_,_⟩,h⟩; exact ⟨h,by omega⟩
  · rintro ⟨h,hn0⟩
    have ha : 0<a.1 := by nlinarith
    have hb : 0<a.2 := by nlinarith
    exact ⟨⟨ha,hb,by simpa only [h] using hn'.2⟩,h⟩

theorem contourSum_mul_pairs (f g : ArithmeticFunction ℝ) (x : ℝ) :
    contourSum (f*g) x=∑ a∈contourPairs x,f a.1*g a.2 := by
  have hmap : ∀ a∈contourPairs x,a.1*a.2∈contourBelow x := by
    intro a ha
    rcases mem_contourPairs.mp ha with ⟨ha,hb,h⟩
    exact mem_contourBelow.mpr ⟨Nat.mul_pos ha hb,h⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun a => f a.1*g a.2)]
  unfold contourSum
  apply Finset.sum_congr rfl
  intro n hn
  rw [contourPairs_fiber hn,mul_apply]

theorem contourBelow_div_filter {x : ℝ} {d : ℕ} (hd : d∈contourBelow x) :
    (contourBelow x).filter (fun n => (d*n:ℕ)<x)=contourBelow (x/(d:ℝ)) := by
  have hd' := mem_contourBelow.mp hd
  have hd0 : (0:ℝ)<d := by exact_mod_cast hd'.1
  have hd1 : (1:ℝ)≤d := by exact_mod_cast hd'.1
  have hx : 0<x := lt_trans hd0 hd'.2
  ext n
  simp only [Finset.mem_filter,mem_contourBelow,Nat.cast_mul]
  constructor
  · rintro ⟨⟨hn,_⟩,h⟩
    exact ⟨hn,(lt_div_iff₀ hd0).mpr (by simpa [mul_comm] using h)⟩
  · rintro ⟨hn,h⟩
    have hnx : (n:ℝ)<x := h.trans_le (div_le_self hx.le hd1)
    exact ⟨⟨hn,hnx⟩,by simpa [mul_comm] using (lt_div_iff₀ hd0).mp h⟩

/-- Finite Dirichlet convolution at every real cutoff; no convergence assumptions. -/
theorem contourSum_convolution (f g : ArithmeticFunction ℝ) (x : ℝ) :
    contourSum (f*g) x=∑ d∈contourBelow x,f d*contourSum g (x/(d:ℝ)) := by
  rw [contourSum_mul_pairs,contourPairs,Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_filter,contourBelow_div_filter hd]
  simp only [contourSum,Finset.mul_sum]

def Q6 (x : ℝ) : ℝ := contourSum qContourArithmetic x
def G2 (x : ℝ) : ℝ := contourSum gContourArithmetic x
def D6 (x : ℝ) : ℝ := contourSum d6Arithmetic x
def T6 (x : ℝ) : ℝ := contourSum t6Arithmetic x

theorem Q6_convolution (x : ℝ) :
    Q6 x=∑ d∈contourBelow x,qContourCorrection d*D6 (x/(d:ℝ)) := by
  rw [Q6,← qContourArithmetic_convolution,mul_comm,contourSum_convolution]
  rfl

theorem G2_convolution (x : ℝ) :
    G2 x=∑ d∈contourBelow x,gContourCorrection d*T6 (x/(d:ℝ)) := by
  rw [G2,← gContourArithmetic_convolution,mul_comm,contourSum_convolution]
  rfl

end
end TwinJacobsthal
