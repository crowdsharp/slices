import Subcubic.FullSquareDeletion
import Oppermann.SieveLosses

/-! The analytic square-loss bound in Lemma 4.3, with the full upper endpoint
sqrt(U). The only analytic premises are the existing named prime-square and
prime-counting inputs. Strict interval endpoints remove an equality endpoint
from the prime count without silently discarding a possible contribution. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem full_square_loss_eq_strict {A : Finset ℕ} {z U : ℝ} (hU : 0≤U) (hpos : ∀ a ∈ A, 0<a)
    (hmax : ∀ a ∈ A, (a : ℝ)<U) :
    (∑ p ∈ primeSquareWindow z U, ((divisibleSet A (p^2)).card : ℝ)) =
      ∑ p ∈ primeWindow z (Real.sqrt U), ((divisibleSet A (p^2)).card : ℝ) := by
  classical
  have hsub : primeWindow z (Real.sqrt U) ⊆ primeSquareWindow z U := by
    intro p hp
    obtain ⟨hpp,hpz,hpu⟩ := mem_primeWindow.mp hp
    exact mem_primeSquareWindow.mpr ⟨hpp,hpz,hpu.le⟩
  symm
  apply Finset.sum_subset hsub
  intro p hp hnot
  obtain ⟨hpp,hpz,hpu⟩ := mem_primeSquareWindow.mp hp
  have he : (p : ℝ)=Real.sqrt U := by
    by_contra hn
    exact hnot (mem_primeWindow.mpr ⟨hpp,hpz,lt_of_le_of_ne hpu hn⟩)
  have hzero : divisibleSet A (p^2)=∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨haA,hd⟩ := Finset.mem_filter.mp ha
    have hle : (p : ℝ)^2≤a := by exact_mod_cast Nat.le_of_dvd (hpos a haA) hd
    rw [he, Real.sq_sqrt hU] at hle
    exact (hmax a haA).not_le hle
  simp [hzero]

theorem full_square_loss_from_divisibility
    (hprime : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    {A : Finset ℕ} {z U K : ℝ} (hU : 1<U) (hz : 13≤z) (hK : 0≤K)
    (hpos : ∀ a ∈ A, 0<a) (hmax : ∀ a ∈ A, (a : ℝ)<U)
    (hdiv : ∀ p ∈ primeWindow z (Real.sqrt U),
      ((divisibleSet A (p^2)).card : ℝ)<K/(p : ℝ)^2+1) :
    (∑ p ∈ primeSquareWindow z U, ((divisibleSet A (p^2)).card : ℝ)) <
      K*((222/100 : ℝ)/((z-1)*Real.log (z-1)))+
      Real.sqrt U/Real.log (Real.sqrt U)*(1+3/(2*Real.log (Real.sqrt U))) := by
  rw [full_square_loss_eq_strict (by linarith : 0≤U) hpos hmax]
  have hsqrt : 1<Real.sqrt U := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ)≤1) hU
  have hsum := Finset.sum_le_sum (fun p hp => (hdiv p hp).le)
  have hid : (∑ p ∈ primeWindow z (Real.sqrt U), (K/(p : ℝ)^2+1)) =
      K*(∑ p ∈ primeWindow z (Real.sqrt U), 1/(p : ℝ)^2)+
        (primeWindow z (Real.sqrt U)).card := by
    simp only [Finset.sum_add_distrib, div_eq_mul_inv, one_mul, ← Finset.mul_sum]
    simp
  rw [hid] at hsum
  have hp := mul_le_mul_of_nonneg_left (prime_square_window_bound hprime (y := Real.sqrt U) hz) hK
  have hc := prime_window_count_bound hpi (z := z) hsqrt
  linarith only [hsum,hp,hc]

theorem sqrt_prime_count_expression_le {X U : ℝ} (hX : 1<X) (hXU : X≤U) :
    Real.sqrt U/Real.log (Real.sqrt U)*(1+3/(2*Real.log (Real.sqrt U))) ≤
      2*Real.sqrt U/Real.log X*(1+3/Real.log X) := by
  have hU : 0<U := by linarith
  have hlX := Real.log_pos hX
  have hlU := Real.log_pos (hX.trans_le hXU)
  have hlog := Real.log_le_log (by linarith : 0<X) hXU
  rw [Real.log_sqrt hU.le]
  have he : Real.sqrt U/(Real.log U/2)*(1+3/(2*(Real.log U/2))) =
      2*Real.sqrt U/Real.log U*(1+3/Real.log U) := by field_simp [hlU.ne']; ring_nf; simp
  rw [he]
  apply mul_le_mul
  · exact div_le_div_of_nonneg_left (by positivity) hlX hlog
  · exact add_le_add_left (div_le_div_of_nonneg_left (by norm_num) hlX hlog) 1
  · positivity
  · positivity

/-- Equation (4) for an actual subcubic odd board, including all prime squares
up to sqrt((x+1)^beta-1), under the same published inputs as before. -/
theorem subcubic_full_square_loss_bound
    (hprime : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    {x β z : ℝ} (hx : 1≤x) (hβlo : (247/100 : ℝ)≤β) (hβhi : β≤5/2)
    (hX : (132*10^40 : ℝ)≤x^β) (hz : 13≤z) :
    (∑ p ∈ primeSquareWindow z ((x+1)^β-1),
      ((divisibleSet (powerOddInterval β x) (p^2)).card : ℝ)) <
      ((powerOddInterval β x).card : ℝ)*((222/100 : ℝ)/((z-1)*Real.log (z-1)))+
      2*Real.sqrt ((x+1)^β-1)/Real.log (x^β)*(1+3/Real.log (x^β)) := by
  have hwidth := uniform_power_interval_width (uniform_subcubic_base_lower hx hβhi hX)
    (by linarith : 2≤β)
  have hU : 1<(x+1)^β-1 := by linarith
  have hraw := full_square_loss_from_divisibility hprime hpi hU hz
    (Nat.cast_nonneg (powerOddInterval β x).card)
    (by intro a ha
        have hh := (mem_powerOddInterval.mp ha).1.1
        have hapos : (0 : ℝ)<a := by linarith only [hX,hh]
        exact_mod_cast hapos)
    (fun a ha => (mem_powerOddInterval.mp ha).1.2) (by
      intro p hp
      have hpp := (mem_primeWindow.mp hp).1
      have hpz := (mem_primeWindow.mp hp).2.1
      have hne : p≠2 := by intro he; subst p; norm_num at hpz; linarith only [hpz,hz]
      have ho := hpp.odd_of_ne_two hne
      have herr := (abs_lt.mp (powerOddInterval_divisibility_error hx hβlo hβhi hX (d := p^2) ho.pow)).2
      push_cast at herr
      linarith only [herr])
  exact hraw.trans_le (add_le_add_left
    (sqrt_prime_count_expression_le (by linarith : 1<x^β) (by linarith : x^β≤(x+1)^β-1)) _)

end Subcubic
