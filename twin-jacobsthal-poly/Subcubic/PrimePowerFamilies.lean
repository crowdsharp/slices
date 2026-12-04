import Subcubic.PrimeRadical
import Mathlib.Tactic.NormNum.Prime

/-! The extra prime-power families in Lemma 4.5. Both disjointness between
families and injectivity within each family are proved explicitly. -/
namespace Subcubic

def WheelBase (W : ℝ) (p u : ℕ) : Prop :=
  W/(p:ℝ)^2 < u ∧ (u:ℝ) ≤ W/p ∧
    ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ u

def PrimePowerFamily (W : ℝ) (p n : ℕ) : Prop :=
  ∃ e u : ℕ, 2 ≤ e ∧ WheelBase W p u ∧ n=p^e*u

theorem wheelBase_of_coprime {W : ℝ} {p u B : ℕ}
    (hlo : W/(p:ℝ)^2 < u) (hhi : (u:ℝ) ≤ W/p) (hcop : u.Coprime B)
    (hcover : ∀ q : ℕ, q.Prime → q<p → q ∣ B) : WheelBase W p u := by
  refine ⟨hlo,hhi,?_⟩
  intro q hq hqp hqu
  have hd := Nat.dvd_gcd hqu (hcover q hq hqp)
  rw [hcop.gcd_eq_one] at hd
  exact hq.ne_one (Nat.dvd_one.mp hd)

theorem wheelBase_three {W : ℝ} {u : ℕ} (hlo : W/9 < u) (hhi : (u:ℝ) ≤ W/3)
    (hu : Odd u) : WheelBase W 3 u := by
  refine ⟨by norm_num; exact hlo, hhi, ?_⟩
  intro q hq hq3
  have h2 := hq.two_le
  have he : q=2 := by omega
  subst q
  exact hu.not_two_dvd_nat

theorem wheelBase_five {W : ℝ} {u : ℕ} (hlo : W/25 < u) (hhi : (u:ℝ) ≤ W/5)
    (hu : u.Coprime 6) : WheelBase W 5 u := by
  apply wheelBase_of_coprime (by norm_num; exact hlo) hhi hu
  intro q hq hqp
  have h2 := hq.two_le
  interval_cases q <;> norm_num at hq ⊢

theorem wheelBase_seven {W : ℝ} {u : ℕ} (hlo : W/49 < u) (hhi : (u:ℝ) ≤ W/7)
    (hu : u.Coprime 30) : WheelBase W 7 u := by
  apply wheelBase_of_coprime (by norm_num; exact hlo) hhi hu
  intro q hq hqp
  have h2 := hq.two_le
  interval_cases q <;> norm_num at hq ⊢

theorem wheelBase_pos {W : ℝ} {p u : ℕ} (hW : 0 < W) (hp : 0 < p)
    (hu : WheelBase W p u) : 0 < u := by
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  have hpos := (div_pos hW (sq_pos_of_pos hpR)).trans hu.1
  exact_mod_cast hpos

theorem wheelBase_odd {W : ℝ} {p u : ℕ} (hp : 2 < p) (hu : WheelBase W p u) : Odd u := by
  have hnot := hu.2.2 2 Nat.prime_two hp
  exact Nat.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using hnot)

theorem primePowerFamily_pos {W : ℝ} {p n : ℕ} (hW : 0 < W) (hp : p.Prime)
    (hn : PrimePowerFamily W p n) : 0 < n := by
  obtain ⟨e,u,he,hu,rfl⟩ := hn
  exact Nat.mul_pos (pow_pos hp.pos _) (wheelBase_pos hW hp.pos hu)

theorem primePowerFamily_gt {W : ℝ} {p n : ℕ} (hW : 0 < W) (hp : p.Prime)
    (hn : PrimePowerFamily W p n) : W < n := by
  obtain ⟨e,u,he,hu,rfl⟩ := hn
  have hpR : (0:ℝ)<p := by exact_mod_cast hp.pos
  have huR : (0:ℝ)<u := by exact_mod_cast wheelBase_pos hW hp.pos hu
  have hlow : W < (u:ℝ)*p^2 := (div_lt_iff₀ (sq_pos_of_pos hpR)).mp hu.1
  have hpow : (p:ℝ)^2 ≤ (p:ℝ)^e :=
    pow_le_pow_right₀ (by exact_mod_cast hp.one_le) he
  push_cast
  nlinarith

theorem primePowerFamily_radical_le {W : ℝ} {p n : ℕ} (hW : 0 < W) (hp : p.Prime)
    (hn : PrimePowerFamily W p n) : (primeRadical n:ℝ) ≤ W := by
  obtain ⟨e,u,he,hu,rfl⟩ := hn
  have hup := wheelBase_pos hW hp.pos hu
  rw [primeRadical_mul_prime_pow hp hup (by omega)]
  have hr : (primeRadical (p*u):ℝ) ≤ (p*u:ℕ) := by
    exact_mod_cast primeRadical_le (Nat.mul_pos hp.pos hup)
  have hpR : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hm := (le_div_iff₀ hpR).mp hu.2.1
  push_cast at hr
  nlinarith

theorem primePowerFamily_odd {W : ℝ} {p n : ℕ} (hp : Odd p) (hp2 : 2 < p)
    (hn : PrimePowerFamily W p n) : Odd n := by
  obtain ⟨e,u,he,hu,rfl⟩ := hn
  exact hp.pow.mul (wheelBase_odd hp2 hu)

theorem primePowerFamily_prime_dvd {W : ℝ} {p n : ℕ}
    (hn : PrimePowerFamily W p n) : p ∣ n := by
  obtain ⟨e,u,he,hu,rfl⟩ := hn
  exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) u

theorem primePowerFamily_least_prime {W : ℝ} {p n q : ℕ} (hp : p.Prime)
    (hn : PrimePowerFamily W p n) (hq : q.Prime) (hqn : q ∣ n) : p ≤ q := by
  obtain ⟨e,u,he,hu,rfl⟩ := hn
  rcases hq.dvd_mul.mp hqn with hpow | hqu
  · have hqp := hq.dvd_of_dvd_pow hpow
    have heq := (hp.dvd_iff_eq hq.ne_one).mp hqp
    omega
  · by_contra h
    exact hu.2.2 q hq (by omega) hqu

theorem primePowerFamily_disjoint {W : ℝ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : Disjoint {n | PrimePowerFamily W p n} {n | PrimePowerFamily W q n} := by
  apply Set.disjoint_left.mpr
  intro n hpn hqn
  have h1 := primePowerFamily_least_prime hp hpn hq (primePowerFamily_prime_dvd hqn)
  have h2 := primePowerFamily_least_prime hq hqn hp (primePowerFamily_prime_dvd hpn)
  exact hpq (Nat.le_antisymm h1 h2)

theorem primePowerFamily_disjoint_initial {W : ℝ} {p : ℕ} (hW : 0 < W) (hp : p.Prime) :
    Disjoint {n : ℕ | (n:ℝ) ≤ W} {n | PrimePowerFamily W p n} := by
  apply Set.disjoint_left.mpr
  intro n hlow hfamily
  exact (primePowerFamily_gt hW hp hfamily).not_le hlow

theorem wheelBase_scaled_separation {W : ℝ} {p u v : ℕ} (hp : 0 < p)
    (hu : WheelBase W p u) (hv : WheelBase W p v) : ¬ p*u ≤ v := by
  have hpR : (0:ℝ)<p := by exact_mod_cast hp
  intro h
  have hR : (p:ℝ)*u ≤ v := by exact_mod_cast h
  have hlo := (div_lt_iff₀ (sq_pos_of_pos hpR)).mp hu.1
  have hhi := (le_div_iff₀ hpR).mp hv.2.1
  nlinarith

theorem primePowerFamily_exponent_unique {W : ℝ} {p e f u v : ℕ} (hp : 1 < p)
    (hu : WheelBase W p u) (hv : WheelBase W p v) (heq : p^e*u=p^f*v) : e=f := by
  have not_lt {e f u v : ℕ} (hu : WheelBase W p u) (hv : WheelBase W p v)
      (heq : p^e*u=p^f*v) (hef : e<f) : False := by
    have hf : f=e+(f-e) := by omega
    rw [hf, pow_add, mul_assoc] at heq
    have huv : u=p^(f-e)*v := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) e) heq
    have hpow : p ≤ p^(f-e) := by
      simpa using pow_le_pow_right₀ hp.le (show 1≤f-e by omega)
    have hpu : p*v ≤ u := by rw [huv]; exact Nat.mul_le_mul_right v hpow
    exact wheelBase_scaled_separation (by omega) hv hu hpu
  rcases lt_trichotomy e f with h | h | h
  · exact False.elim (not_lt hu hv heq h)
  · exact h
  · exact False.elim (not_lt hv hu heq.symm h)

theorem primePowerFamily_param_injective {W : ℝ} {p : ℕ} (hp : 1 < p) :
    Set.InjOn (fun eu : ℕ × ℕ => p^eu.1*eu.2)
      {eu | 2 ≤ eu.1 ∧ WheelBase W p eu.2} := by
  intro eu heu fv hfv heq
  dsimp only at heq
  have he := primePowerFamily_exponent_unique hp heu.2 hfv.2 heq
  have hu : eu.2=fv.2 := by
    rw [he] at heq
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) heq
  exact Prod.ext he hu

end Subcubic
