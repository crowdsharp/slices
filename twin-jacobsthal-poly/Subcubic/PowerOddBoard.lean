import Subcubic.RealOddInterval
import Subcubic.PowerEndpointEstimates

/-! Lemma 4.1(a): the actual subcubic interval, its contiguous odd indexing,
its uniform size estimates and its odd-modulus remainder bound. -/
namespace Subcubic
open scoped BigOperators

noncomputable def powerOddInterval (β x : ℝ) : Finset ℕ :=
  oddRealInterval (x^β) ((x+1)^β-1)

theorem mem_powerOddInterval {β x : ℝ} {a : ℕ} :
    a ∈ powerOddInterval β x ↔ InPowerInterval β x a ∧ Odd a := by
  rw [powerOddInterval, mem_oddRealInterval]
  unfold InPowerInterval
  tauto

theorem powerOddInterval_eq_board {x β : ℝ} (hx : 1 ≤ x)
    (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β) :
    powerOddInterval β x = oddBoard (firstOddIndex (x^β))
      (oddIndexLimit ((x+1)^β-1)-firstOddIndex (x^β)) := by
  exact oddRealInterval_eq_board (by linarith : 1 ≤ x^β)
    (uniform_power_interval_width (uniform_subcubic_base_lower hx hβhi hX) (by linarith))

theorem powerOddInterval_card_error {x β : ℝ} (hx : 1 ≤ x)
    (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β) :
    |((powerOddInterval β x).card : ℝ)-(((x+1)^β-1)-x^β)/2| ≤ 1 := by
  exact oddRealInterval_card_error (by linarith : 1 ≤ x^β)
    (uniform_power_interval_width (uniform_subcubic_base_lower hx hβhi hX) (by linarith))

theorem powerOddInterval_card_derivative_bounds {x β : ℝ} (hx : 1 ≤ x)
    (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β) :
    (1/2 : ℝ)*(1-1/10^14)*β*x^(β-1) ≤ (powerOddInterval β x).card ∧
    ((powerOddInterval β x).card : ℝ) ≤ (1/2 : ℝ)*(1+1/10^14)*β*x^(β-1) := by
  have hlarge := uniform_subcubic_base_lower hx hβhi hX
  have hβ : 2 ≤ β := by linarith
  have hd := power_derivative_large hlarge hβ
  have hi := uniform_power_increment_bounds hlarge hβ hβhi
  have hc := abs_le.mp (powerOddInterval_card_error hx hβlo hβhi hX)
  constructor <;> linarith only [hd,hi.1,hi.2,hc.1,hc.2]

/-- Exactly the paper's K estimates, with X=x^beta and theta=1-1/beta. -/
theorem powerOddInterval_card_bounds {x β : ℝ} (hx : 1 ≤ x)
    (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β) :
    (1/2 : ℝ)*(1-1/10^14)*β*(x^β)^(1-1/β) ≤ (powerOddInterval β x).card ∧
    ((powerOddInterval β x).card : ℝ) ≤ (1/2 : ℝ)*(1+1/10^14)*β*(x^β)^(1-1/β) := by
  rw [power_derivative_reparametrized (by linarith : 0 ≤ x) (by linarith : β ≠ 0)]
  exact powerOddInterval_card_derivative_bounds hx hβlo hβhi hX

theorem powerOddInterval_card_large {x β : ℝ} (hx : 1 ≤ x)
    (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β) :
    (10^16 : ℝ) < (powerOddInterval β x).card := by
  have hlarge := uniform_subcubic_base_lower hx hβhi hX
  have hd := power_derivative_large hlarge (by linarith : 2 ≤ β)
  have hc := (powerOddInterval_card_derivative_bounds hx hβlo hβhi hX).1
  linarith only [hd,hc]

theorem powerOddInterval_nonempty {x β : ℝ} (hx : 1 ≤ x)
    (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β) : (powerOddInterval β x).Nonempty := by
  have hc := powerOddInterval_card_large hx hβlo hβhi hX
  apply Finset.card_pos.mp
  have hh : (0 : ℝ)<(powerOddInterval β x).card := by linarith only [hc]
  exact_mod_cast hh

theorem powerOddInterval_divisibility_error {x β : ℝ} (hx : 1 ≤ x)
    (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β) {d : ℕ} (hd : Odd d) :
    |((Oppermann.divisibleSet (powerOddInterval β x) d).card : ℝ)-
      ((powerOddInterval β x).card : ℝ)/d| < 1 := by
  exact oddRealInterval_divisibility_error (by linarith : 1 ≤ x^β)
    (uniform_power_interval_width (uniform_subcubic_base_lower hx hβhi hX) (by linarith)) hd

theorem powerOddInterval_product_divisibility_error {x β : ℝ} (hx : 1 ≤ x)
    (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β) {p d : ℕ} (hp : Odd p) (hd : Odd d) :
    |((Oppermann.divisibleSet (powerOddInterval β x) (p*d)).card : ℝ)-
      ((powerOddInterval β x).card : ℝ)/(p*d)| < 1 := by
  simpa only [Nat.cast_mul] using powerOddInterval_divisibility_error hx hβlo hβhi hX (hp.mul hd)

theorem powerOddInterval_squarefree_remainder_sum {x β Y : ℝ} (hx : 1 ≤ x)
    (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β) {T : Finset ℕ} (hY : 1 ≤ Y)
    (hT : ∀ d ∈ T, 1 ≤ d ∧ (d : ℝ) ≤ Y ∧ Odd d ∧ Squarefree d) :
    (∑ d ∈ T, |((Oppermann.divisibleSet (powerOddInterval β x) d).card : ℝ)-
      ((powerOddInterval β x).card : ℝ)/d|) ≤ (4/9 : ℝ)*Y+8/9 := by
  exact oddRealInterval_squarefree_remainder_sum (by linarith : 1 ≤ x^β)
    (uniform_power_interval_width (uniform_subcubic_base_lower hx hβhi hX) (by linarith)) hY hT

end Subcubic
