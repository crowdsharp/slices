import Subcubic.PowerIntervals
import Oppermann.Ladder
import Oppermann.Backup

/-! Odd witnesses in the finite Oppermann bridges. The external inputs retain
exactly their previous strength; oddness is proved, not added to an assumption. -/
namespace Subcubic

def BothOddAlmostPrime (k n : ℕ) : Prop :=
  (∃ a, Oppermann.Lower n a ∧ Odd a ∧ Oppermann.omega a ≤ k) ∧
  (∃ a, Oppermann.Upper n a ∧ Odd a ∧ Oppermann.omega a ≤ k)

theorem bothOddAlmostPrime_mono {k l n : ℕ} (hkl : k ≤ l)
    (h : BothOddAlmostPrime k n) : BothOddAlmostPrime l n := by
  obtain ⟨⟨a,ha,hoa,hka⟩,⟨b,hb,hob,hkb⟩⟩ := h
  exact ⟨⟨a,ha,hoa,hka.trans hkl⟩,⟨b,hb,hob,hkb.trans hkl⟩⟩

theorem bothOddAlmostPrime_forget {k n : ℕ} (h : BothOddAlmostPrime k n) :
    Oppermann.BothAlmostPrime k n := by
  obtain ⟨⟨a,ha,_,hka⟩,⟨b,hb,_,hkb⟩⟩ := h
  exact ⟨⟨a,ha,hka⟩,⟨b,hb,hkb⟩⟩

theorem prime_of_omega_le_one {a : ℕ} (ha : 2 ≤ a) (hω : Oppermann.omega a ≤ 1) :
    a.Prime := by
  have hprod := Nat.prod_primeFactorsList (by omega : a ≠ 0)
  unfold Oppermann.omega at hω
  cases hfac : a.primeFactorsList with
  | nil => simp [hfac] at hprod; omega
  | cons p ps =>
    cases ps with
    | nil =>
      have hp := Nat.prime_of_mem_primeFactorsList
        (show p ∈ a.primeFactorsList by simp [hfac])
      simp only [hfac, List.prod_cons, List.prod_nil, mul_one] at hprod
      exact hprod ▸ hp
    | cons q qs => simp [hfac] at hω

theorem prime_half_intervals_are_odd {n : ℕ} (hn : 2 ≤ n)
    (h : Oppermann.BothAlmostPrime 1 n) : BothOddAlmostPrime 1 n := by
  obtain ⟨⟨a,ha,hωa⟩,⟨b,hb,hωb⟩⟩ := h
  have ha2 : 2 < a := by have := ha.1; nlinarith
  have hb2 : 2 < b := by have := hb.1; nlinarith
  exact ⟨⟨a,ha,(prime_of_omega_le_one ha2.le hωa).odd_of_ne_two (by omega),hωa⟩,
    ⟨b,hb,(prime_of_omega_le_one hb2.le hωb).odd_of_ne_two (by omega),hωb⟩⟩

theorem odd_simultaneous_half_interval_rescaling
    {G X p lo hi n : ℕ} (hgap : Oppermann.GapBound G X) (hG : 2 ≤ G)
    (hp : p.Prime) (hodd : Odd p) (hlo : p*G < lo) (hhi : (hi+1)^2 < p*X)
    (hnlo : lo ≤ n) (hnhi : n ≤ hi) :
    ∃ qm qp : ℕ, qm.Prime ∧ qp.Prime ∧
      Oppermann.Lower n (p*qm) ∧ Oppermann.Upper n (p*qp) ∧
      Odd (p*qm) ∧ Odd (p*qp) ∧ Oppermann.omega (p*qm) = 2 ∧
      Oppermann.omega (p*qp) = 2 := by
  obtain ⟨qm,qp,hqm,hqp,hl,hu,hωm,hωp⟩ :=
    Oppermann.simultaneous_half_interval_rescaling hgap hG hp hlo hhi hnlo hnhi
  have hpn : 2*p < n := by nlinarith
  have hqm2 : qm ≠ 2 := by intro he; rw [he] at hl; have := hl.1; nlinarith [hp.pos]
  have hqp2 : qp ≠ 2 := by intro he; rw [he] at hu; have := hu.1; nlinarith [hp.pos]
  exact ⟨qm,qp,hqm,hqp,hl,hu,hodd.mul (hqm.odd_of_ne_two hqm2),
    hodd.mul (hqp.odd_of_ne_two hqp2),hωm,hωp⟩

theorem block_bothOddAlmostPrime {G X p lo hi n : ℕ}
    (hgap : Oppermann.GapBound G X) (hG : 2 ≤ G) (hp : p.Prime) (hodd : Odd p)
    (hlo : p*G < lo) (hhi : (hi+1)^2 < p*X) (hnlo : lo ≤ n) (hnhi : n ≤ hi) :
    BothOddAlmostPrime 2 n := by
  obtain ⟨qm,qp,_,_,hl,hu,hom,hop,hωm,hωp⟩ :=
    odd_simultaneous_half_interval_rescaling hgap hG hp hodd hlo hhi hnlo hnhi
  exact ⟨⟨p*qm,hl,hom,hωm.le⟩,⟨p*qp,hu,hop,hωp.le⟩⟩

end Subcubic
