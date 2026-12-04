import Subcubic.ContinuousRescaling

/-! One-gap collision avoidance on either side of the prescribed factor.
These strengthen the available ladder interfaces without changing any old row. -/
namespace Subcubic

theorem distinct_prime_in_real_interval_one_gap {G X p : ℕ} {a b : ℝ}
    (hgap : Oppermann.GapBound G X) (ha : 2 ≤ a) (hb : b ≤ X)
    (hwidth : a+(G : ℝ) < b) (havoid : (p : ℝ) ≤ a ∨ b ≤ p) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≠ p ∧ a < q ∧ (q : ℝ) < b := by
  have hab : a < b := by have : (0 : ℝ) ≤ G := Nat.cast_nonneg G; linarith
  obtain ⟨q,hq,hqa,hqu⟩ := prime_after_real hgap ha (hab.trans_le hb)
  have hqb : (q : ℝ) < b := hqu.trans_lt hwidth
  have hodd : Odd q := hq.odd_of_ne_two (by intro h; subst q; norm_num at hqa; linarith)
  refine ⟨q,hq,hodd,?_,hqa,hqb⟩
  intro he
  subst q
  rcases havoid with h | h <;> linarith

/-- The lower-square guard is the new beta=2.30 branch. The upper-square
guard is retained in the same statement, with the strict endpoint offset. -/
theorem continuous_semiprime_block_one_gap {G X p : ℕ} {β lo hi x : ℝ}
    (hgap : Oppermann.GapBound G X) (hp : p.Prime) (hop : Odd p)
    (hβ : 1 < β) (hlo : 0 < lo) (hstart : 2*p ≤ lo^β)
    (hwidth : (G : ℝ)*p+1 < β*lo^(β-1))
    (hmax : (hi+1)^β < p*X)
    (hguard : (p : ℝ)^2 ≤ lo^β ∨ (hi+1)^β ≤ (p : ℝ)^2+1)
    (hxlo : lo ≤ x) (hxhi : x ≤ hi) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ InPowerInterval β x (p*q) ∧
      OddSquarefreeAlmostPrime 2 (p*q) ∧ Oppermann.omega (p*q) = 2 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hx : 0 < x := hlo.trans_le hxlo
  have hlow := Real.rpow_le_rpow hlo.le hxlo (by linarith : 0 ≤ β)
  have hderiv := Real.rpow_le_rpow hlo.le hxlo (by linarith : 0 ≤ β-1)
  have hupper := Real.rpow_le_rpow (by linarith : 0 ≤ x+1)
    (by linarith : x+1 ≤ hi+1) (by linarith : 0 ≤ β)
  have hinc := power_increment_strict hx hβ
  let a : ℝ := x^β/p
  let b : ℝ := ((x+1)^β-1)/p
  have ha : 2 ≤ a := (le_div_iff₀ hpR).mpr (hstart.trans hlow)
  have hb : b ≤ X := (div_le_iff₀ hpR).mpr (by nlinarith)
  have hw : a+(G : ℝ) < b := by
    apply (lt_div_iff₀ hpR).mpr
    have he : a*(p : ℝ) = x^β := div_mul_cancel₀ _ hpR.ne'
    nlinarith
  have havoid : (p : ℝ) ≤ a ∨ b ≤ p := by
    rcases hguard with h | h
    · left
      apply (le_div_iff₀ hpR).mpr
      nlinarith
    · right
      apply (div_le_iff₀ hpR).mpr
      nlinarith
  obtain ⟨q,hq,hoq,hne,hqa,hqb⟩ :=
    distinct_prime_in_real_interval_one_gap hgap ha hb hw havoid
  have hprod := distinct_odd_prime_product hp hq hop hoq hne.symm
  refine ⟨q,hq,hne,?_,hprod.1,hprod.2⟩
  constructor
  · have := (div_lt_iff₀ hpR).mp hqa
    push_cast
    nlinarith
  · have := (lt_div_iff₀ hpR).mp hqb
    push_cast
    nlinarith

end Subcubic
