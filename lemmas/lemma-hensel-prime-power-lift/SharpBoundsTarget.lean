import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp

namespace CrowdSharp.Lemmas

/-- Explicit unique Hensel lift from mod p^k to mod p^(k+1) when p does not divide f'(a). -/
def hensel_prime_power_lift_spec : Prop :=
  ∀ (p k : ℕ) (f : Polynomial ℤ) (a : ℤ),
    Nat.Prime p → 1 ≤ k →
    ((p : ℤ) ^ k ∣ f.eval a) →
    ¬ ((p : ℤ) ∣ f.derivative.eval a) →
    ∃! t : ZMod p,
      ((p : ℤ) ^ (k + 1) ∣ f.eval (a + (t.val : ℤ) * (p : ℤ) ^ k))

theorem target_lemma : hensel_prime_power_lift_spec := by
  intro p k f a hp hk ha hd
  letI : Fact p.Prime := ⟨hp⟩
  let P : ℤ := (p:ℤ)^k
  obtain ⟨b,hb⟩ := ha
  have hn : P≠0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  let d : ZMod p := (f.derivative.eval a : ℤ)
  have hd' : d≠0 := fun hz => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
  have hP : (P : ZMod p)=0 := by simp [P,show k≠0 by omega]
  have crit (t : ZMod p) :
      (p:ℤ)^(k+1) ∣ f.eval (a+(t.val:ℤ)*P) ↔ d*t+(b:ZMod p)=0 := by
    obtain ⟨c,hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add a ((t.val:ℤ)*P)
    have eqn : f.eval (a+(t.val:ℤ)*P) = P*(c*(t.val:ℤ)^2*P+f.derivative.eval a*(t.val:ℤ)+b) := by
      rw [←hc,hb]; change _+P*b=_; ring
    rw [eqn,pow_succ,mul_dvd_mul_iff_left hn,←ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [hP,d]
  refine ⟨-(b:ZMod p)/d,(crit _).2 (by field_simp; ring),?_⟩
  intro t ht
  apply (eq_div_iff hd').2
  have he := (crit t).1 ht
  linear_combination he

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
