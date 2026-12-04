import Subcubic.SquareContainment

/-! Real-endpoint prime gaps and avoidance of a prescribed prime factor. -/
namespace Subcubic

def requiredGap (G X p : ℕ) : ℕ := if p ≤ X then 2*G else G

theorem prime_after_real {G X : ℕ} {a : ℝ} (hgap : Oppermann.GapBound G X)
    (ha : 2 ≤ a) (hX : a < X) :
    ∃ q : ℕ, q.Prime ∧ a < q ∧ (q : ℝ) ≤ a+G := by
  have ha0 : 0 ≤ a := by linarith
  have hm : 2 ≤ ⌊a⌋₊ := Nat.le_floor (by simpa using ha)
  have hmX : ⌊a⌋₊ < X := (Nat.floor_lt ha0).mpr hX
  obtain ⟨q,hq,hlo,hhi⟩ := Oppermann.prime_after_integer hgap hm hmX
  refine ⟨q,hq,Nat.lt_of_floor_lt hlo,?_⟩
  have hcast : (q : ℝ) ≤ (⌊a⌋₊ : ℝ)+G := by exact_mod_cast hhi
  linarith [Nat.floor_le ha0]

theorem gap_le_requiredGap (G X p : ℕ) : G ≤ requiredGap G X p := by
  unfold requiredGap
  split <;> omega

/-- Two gap lengths suffice to avoid p; when p>X one gap suffices. -/
theorem distinct_prime_in_real_interval {G X p : ℕ} {a b : ℝ}
    (hgap : Oppermann.GapBound G X) (ha : 2 ≤ a) (hb : b ≤ X)
    (hwidth : a+(requiredGap G X p : ℝ) < b) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ≠ p ∧ a < q ∧ (q : ℝ) < b := by
  have hG : (G : ℝ) ≤ requiredGap G X p := by exact_mod_cast gap_le_requiredGap G X p
  have hab : a < b := by have : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg G; linarith
  obtain ⟨q,hq,haq,hqhi⟩ := prime_after_real hgap ha (hab.trans_le hb)
  have hqb : (q : ℝ) < b := by linarith
  have hqodd : Odd q := hq.odd_of_ne_two (by intro h; subst q; norm_num at haq; linarith)
  by_cases hqp : q = p
  · subst q
    have hpX : p < X := by exact_mod_cast hqb.trans_le hb
    have hreq : requiredGap G X p = 2*G := if_pos hpX.le
    rw [hreq] at hwidth
    obtain ⟨r,hr,hpr,hrhi⟩ := Oppermann.prime_after_integer hgap hq.two_le hpX
    have hprR : (p : ℝ) < r := by exact_mod_cast hpr
    have hrhiR : (r : ℝ) ≤ p+G := by exact_mod_cast hrhi
    have hro : Odd r := hr.odd_of_ne_two (by have := hq.two_le; omega)
    refine ⟨r,hr,hro,by omega,haq.trans hprR,?_⟩
    push_cast at hwidth
    linarith
  · exact ⟨q,hq,hqodd,hqp,haq,hqb⟩

theorem distinct_odd_prime_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q) :
    OddSquarefreeAlmostPrime 2 (p*q) ∧ Oppermann.omega (p*q) = 2 := by
  refine ⟨⟨hop.mul hoq,?_,(Oppermann.omega_mul_primes hp hq).le⟩,
    Oppermann.omega_mul_primes hp hq⟩
  exact (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr hne)).mpr ⟨hp.squarefree,hq.squarefree⟩

end Subcubic
