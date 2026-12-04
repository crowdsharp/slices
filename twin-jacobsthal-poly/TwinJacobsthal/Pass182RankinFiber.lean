import TwinJacobsthal.Pass181RankinCover
import TwinJacobsthal.SelbergOptimizedBound
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

namespace TwinJacobsthal.Pass182
open scoped BigOperators

/-- The starts with a fixed gcd and fixed normalized cofactors. -/
noncomputable def rankinFiber (U x g a b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 U).filter fun u => ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ x < q ∧ x < r ∧
    u = g*a*q ∧ u+2 = g*b*r

/-- Only primes that divide one of the slopes are deleted. -/
noncomputable def rankinFiberSupport (ξ : ℝ) (a b : ℕ) : Finset ℕ :=
  (contourPrimeSupport ξ).filter fun p => ¬ p ∣ a*b

theorem mem_rankinFiberSupport {ξ : ℝ} {a b p : ℕ} :
    p ∈ rankinFiberSupport ξ a b ↔ p.Prime ∧ 5 ≤ p ∧ (p:ℝ) < ξ ∧ ¬ p ∣ a*b := by
  simp [rankinFiberSupport, mem_contourPrimeSupport, and_assoc]

theorem rankin_fiber_steps {u v g a b q₀ r₀ q r : ℕ} (hvu : v ≤ u)
    (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hv₁ : v = g*a*q₀) (hv₂ : v+2 = g*b*r₀)
    (hu₁ : u = g*a*q) (hu₂ : u+2 = g*b*r) :
    let t := (u-v)/(g*a*b)
    u = v+g*a*b*t ∧ q = q₀+b*t ∧ r = r₀+a*t := by
  have hq : q₀ ≤ q := (Nat.mul_le_mul_left_iff (Nat.mul_pos hg ha)).mp (hv₁ ▸ hu₁ ▸ hvu)
  have hr : r₀ ≤ r := (Nat.mul_le_mul_left_iff (Nat.mul_pos hg hb)).mp (hv₂ ▸ hu₂ ▸ Nat.add_le_add_right hvu 2)
  have h₁ : g*a*(q-q₀) = u-v := by rw [Nat.mul_sub_left_distrib, ← hu₁, ← hv₁]
  have h₂ : g*b*(r-r₀) = u-v := by
    rw [Nat.mul_sub_left_distrib, ← hu₂, ← hv₂]
    omega
  have he := Nat.eq_of_mul_eq_mul_left hg (by simpa only [Nat.mul_assoc] using h₁.trans h₂.symm)
  have hd : b ∣ q-q₀ := hab.symm.dvd_of_dvd_mul_left ⟨r-r₀, he⟩
  obtain ⟨t,ht⟩ := hd
  have hstep : u-v = g*a*b*t := by rw [← h₁,ht]; ring
  have ht' : (u-v)/(g*a*b) = t := Nat.div_eq_of_eq_mul_right (by positivity) hstep
  have he₂ : r-r₀ = a*t := by
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [← he,ht]
    ring
  dsimp
  rw [ht']
  omega

theorem rankin_fiber_odd_prime_steps {u v g a b q₀ r₀ q r : ℕ} (hvu : v ≤ u)
    (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hv₁ : v = g*a*q₀) (hv₂ : v+2 = g*b*r₀)
    (hu₁ : u = g*a*q) (hu₂ : u+2 = g*b*r)
    (hq₀ : q₀%2 = 1) (hr₀ : r₀%2 = 1) (hq : q%2 = 1) (hr : r%2 = 1) :
    let t := (u-v)/(2*g*a*b)
    u = v+2*g*a*b*t ∧ q = q₀+(2*b)*t ∧ r = r₀+(2*a)*t := by
  let s := (u-v)/(g*a*b)
  have hstep : u = v+g*a*b*s ∧ q = q₀+b*s ∧ r = r₀+a*s :=
    rankin_fiber_steps hvu hg ha hb hab hv₁ hv₂ hu₁ hu₂
  obtain ⟨hs,hqs,hrs⟩ := hstep
  have hEven : s % 2 = 0 := by
    by_cases h : s % 2 = 0
    · exact h
    exfalso
    have h1 : s % 2 = 1 := by omega
    have hq' := congrArg (· % 2) hqs
    have hr' := congrArg (· % 2) hrs
    simp only [hq,hr,Nat.add_mod,Nat.mul_mod,hq₀,hr₀,h1,mul_one,Nat.mod_mod] at hq' hr'
    have hda : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
    have hdb : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
    exact Nat.prime_two.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hda hdb)
  have hhalf : s = 2*(s/2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hEven)).symm
  have hs' : u-v = (2*g*a*b)*(s/2) := by
    rw [hs,Nat.add_sub_cancel_left]
    calc
      g*a*b*s = g*a*b*(2*(s/2)) := by
        exact congrArg (fun n => g*a*b*n) hhalf
      _ = _ := by ring
  have ht : (u-v)/(2*g*a*b) = s/2 := Nat.div_eq_of_eq_mul_right (by positivity) hs'
  dsimp only
  rw [ht]
  refine ⟨hs.trans ?_,hqs.trans ?_,hrs.trans ?_⟩ <;>
    nth_rw 1 [hhalf] <;> ring

noncomputable def rankinFiberBad (a b q r p : ℕ) : Finset ℕ :=
  {(-(q : ZMod p) * (b : ZMod p)⁻¹).val, (-(r : ZMod p) * (a : ZMod p)⁻¹).val}

theorem rankin_fiber_bad_lt {a b q r p : ℕ} (hp : p.Prime)
    {s : ℕ} (hs : s ∈ rankinFiberBad a b q r p) : s < p := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  simp only [rankinFiberBad, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> exact ZMod.val_lt _

private theorem zmod_mul_inv_of_not_dvd {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) :
    (a : ZMod p)*(a : ZMod p)⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one a (hp.coprime_iff_not_dvd.mpr ha).symm

theorem rankin_fiber_bad_card {g a b q r p c : ℕ} (hp : p.Prime) (hc : ¬ p ∣ c)
    (h : ¬ p ∣ a*b) (he : g*a*q+c = g*b*r) :
    (rankinFiberBad a b q r p).card = 2 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have ha := zmod_mul_inv_of_not_dvd hp (fun ha => h (dvd_mul_of_dvd_left ha b))
  have hb := zmod_mul_inv_of_not_dvd hp (fun hb => h (dvd_mul_of_dvd_right hb a))
  have hne : (-(q : ZMod p) * (b : ZMod p)⁻¹).val ≠ (-(r : ZMod p) * (a : ZMod p)⁻¹).val := by
    intro hval
    have hval' := ZMod.val_injective p hval
    have hz : -(q:ZMod p)*(a:ZMod p) = -(r:ZMod p)*(b:ZMod p) := by
      calc
        _ = (-(q:ZMod p)*(b:ZMod p)⁻¹)*(a:ZMod p)*(b:ZMod p) := by
          calc
            _ = (-(q:ZMod p)*(a:ZMod p))*1 := by rw [mul_one]
            _ = _ := by rw [← hb]; ring
        _ = (-(r:ZMod p)*(a:ZMod p)⁻¹)*(a:ZMod p)*(b:ZMod p) := by rw [hval']
        _ = _ := by
          calc
            _ = (-(r:ZMod p)*(b:ZMod p))*((a:ZMod p)*(a:ZMod p)⁻¹) := by ring
            _ = _ := by rw [ha,mul_one]
    have hh : (g : ZMod p)*(a : ZMod p)*(q : ZMod p)+(c : ZMod p) =
        (g : ZMod p)*(b : ZMod p)*(r : ZMod p) := by
      simpa only [Nat.cast_add,Nat.cast_mul] using congrArg (fun n : ℕ => (n : ZMod p)) he
    have ht : (c : ZMod p) = 0 := by linear_combination hh + (g : ZMod p)*hz
    exact hc ((ZMod.natCast_zmod_eq_zero_iff_dvd c p).mp ht)
  unfold rankinFiberBad
  rw [Finset.card_insert_of_not_mem (Finset.not_mem_singleton.mpr hne), Finset.card_singleton]

private theorem rankin_fiber_root_dvd {p q b t : ℕ} (hp : p.Prime)
    (hb : ¬ p ∣ b) (ht : t%p = (-(q : ZMod p)*(b : ZMod p)⁻¹).val) :
    p ∣ q+b*t := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hu := congrArg (fun n : ℕ => (n : ZMod p)) ht
  dsimp only at hu
  rw [ZMod.natCast_mod, ZMod.natCast_zmod_val] at hu
  apply (ZMod.natCast_zmod_eq_zero_iff_dvd (q+b*t) p).mp
  push_cast
  rw [hu]
  calc
    _ = (q:ZMod p)-(q:ZMod p)*((b:ZMod p)*(b:ZMod p)⁻¹) := by ring
    _ = _ := by rw [zmod_mul_inv_of_not_dvd hp hb,mul_one,sub_self]

theorem rankin_fiber_avoids {a b q r p t : ℕ} (hp : p.Prime) (h : ¬ p ∣ a*b)
    (hq : ¬ p ∣ q+b*t) (hr : ¬ p ∣ r+a*t) : t % p ∉ rankinFiberBad a b q r p := by
  intro hm
  simp only [rankinFiberBad, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with hm | hm
  · exact hq (rankin_fiber_root_dvd hp (fun hd => h (dvd_mul_of_dvd_right hd a)) hm)
  · exact hr (rankin_fiber_root_dvd hp (fun hd => h (dvd_mul_of_dvd_left hd b)) hm)

/-- Rankin's cofactor fiber is injected into an interval sifted by two
distinct residue classes at every prime in the reduced support. -/
theorem rankin_fiber_selberg {U x g a b : ℕ} (hg : 0 < g) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) {ξ : ℝ} (hξ : 1 < ξ) (hξx : ξ ≤ (x:ℝ)) :
    let Q := rankinFiberSupport ξ a b
    ((rankinFiber U x g a b).card : ℚ) ≤
      ((U : ℚ)/((2*g*a*b:ℕ):ℚ)+1)/selbergG2 Q ξ+(selbergQ6 Q ξ/selbergG2 Q ξ)^2 := by
  classical
  dsimp only
  let F := rankinFiber U x g a b
  let Q := rankinFiberSupport ξ a b
  let M := 2*g*a*b
  have hM : 0 < M := by dsimp [M]; positivity
  have hQp (p : ℕ) (hp : p ∈ Q) := (mem_rankinFiberSupport.mp hp).1
  have hQ₅ (p : ℕ) (hp : p ∈ Q) := (mem_rankinFiberSupport.mp hp).2.1
  have hG := selbergG2_pos hQ₅ hξ
  change (F.card : ℚ) ≤ ((U:ℚ)/(M:ℚ)+1)/selbergG2 Q ξ+(selbergQ6 Q ξ/selbergG2 Q ξ)^2
  by_cases hF : F.Nonempty
  · let v := F.min' hF
    have hv : v ∈ F := F.min'_mem hF
    obtain ⟨_,q₀,r₀,hq₀,hr₀,hxq₀,hxr₀,hv₁,hv₂⟩ := Finset.mem_filter.mp hv
    let A := rankinFiberBad (2*a) (2*b) q₀ r₀
    let L := U/M+1
    have hx : 2 ≤ x := by
      have h : (1:ℝ) < x := hξ.trans_le hξx
      exact (by exact_mod_cast h : (1:ℕ) < x)
    have hodd (w : ℕ) (hw : w.Prime) (hwx : x < w) : w % 2 = 1 :=
      hw.eq_two_or_odd.resolve_left (by omega)
    have hl (p : ℕ) (hp : p ∈ Q) : ¬ p ∣ (2*a)*(2*b) := by
      have hₚ := mem_rankinFiberSupport.mp hp
      have hn : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
      simp only [(hQp p hp).dvd_mul, hn, false_or]
      intro h
      exact hₚ.2.2.2 ((hQp p hp).dvd_mul.mpr h)
    have hcard (p : ℕ) (hp : p ∈ Q) : (A p).card = 2 := by
      have hc : ¬ p ∣ 4 := fun h => by
        have := Nat.le_of_dvd (by decide : 0 < 4) h
        have := hQ₅ p hp
        omega
      refine rankin_fiber_bad_card (g := g) (hQp p hp) hc (hl p hp) ?_
      have he : g*a*q₀+2 = g*b*r₀ := by rw [← hv₁, ← hv₂]
      have hh := congrArg (fun z : ℕ => 2*z) he
      convert hh using 1 <;> ring
    have hB (p : ℕ) (hp : p ∈ Q) (t : ℕ) (ht : t ∈ A p) : t < p :=
      rankin_fiber_bad_lt (hQp p hp) ht
    have hinj : F.card ≤ ((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card := by
      apply Finset.card_le_card_of_injOn (fun u => (u-v)/M)
      · intro u hu
        obtain ⟨huI,q,r,hq,hr,hqx,hrx,hu₁,hu₂⟩ := Finset.mem_filter.mp hu
        have hmin : v ≤ u := F.min'_le u hu
        obtain ⟨heq,hqt,hrt⟩ := rankin_fiber_odd_prime_steps hmin hg ha hb hab hv₁ hv₂ hu₁ hu₂
          (hodd _ hq₀ hxq₀) (hodd _ hr₀ hxr₀) (hodd _ hq hqx) (hodd _ hr hrx)
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ?_)), ?_⟩
        · exact (Nat.sub_le ..).trans (Finset.mem_Icc.mp huI).2
        · intro p hp
          have hp' : p < x := by exact_mod_cast (mem_rankinFiberSupport.mp hp).2.2.1.trans_le hξx
          have hn (w : ℕ) (hw : w.Prime) (hwx : x < w) : ¬ p ∣ w := by
            intro hd
            rcases (Nat.dvd_prime hw).mp hd with hh | hh
            · have := hQ₅ p hp
              omega
            · omega
          apply rankin_fiber_avoids (hQp p hp) (hl p hp)
          · rw [← hqt]
            exact hn q hq hqx
          · rw [← hrt]
            exact hn r hr hrx
      · intro u hu w hw he'
        obtain ⟨_,q,r,hq,hr,hxq,hxr,hu₁,hu₂⟩ := Finset.mem_filter.mp hu
        obtain ⟨_,q',r',hq',hr',hxq',hxr',hw₁,hw₂⟩ := Finset.mem_filter.mp hw
        have hStep u q r (hum : v ≤ u) (h₁ : u = g*a*q) (h₂ : u+2 = g*b*r)
            (hq : q % 2 = 1) (hr : r % 2 = 1) : u = v+M*((u-v)/M) :=
          (rankin_fiber_odd_prime_steps hum hg ha hb hab hv₁ hv₂ h₁ h₂
            (hodd _ hq₀ hxq₀) (hodd _ hr₀ hxr₀) hq hr).1
        change (u-v)/M = (w-v)/M at he'
        rw [hStep u q r (F.min'_le u hu) hu₁ hu₂ (hodd _ hq hxq) (hodd _ hr hxr),
          hStep w q' r' (F.min'_le w hw) hw₁ hw₂ (hodd _ hq' hxq') (hodd _ hr' hxr'), he']
    have hL : (L:ℚ) ≤ (U:ℚ)/(M:ℚ)+1 := by
      dsimp [L]
      push_cast
      apply add_le_add_right
      apply (le_div_iff₀ (by exact_mod_cast hM)).mpr
      exact_mod_cast Nat.div_mul_le_self U M
    exact (by exact_mod_cast hinj : (F.card:ℚ) ≤ _).trans
      ((selbergPrime_interval_bound hQp hQ₅ hξ A hB hcard L).trans
        (add_le_add_right (div_le_div_of_nonneg_right hL hG.le) _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF,Finset.card_empty,Nat.cast_zero]
    positivity

end TwinJacobsthal.Pass182
