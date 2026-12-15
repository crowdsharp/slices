import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 400000

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Hua's lemma for `k = 2` (Parseval form) — for every `X ≥ 2`,
    the number of solutions to `a² + b² = c² + d²` in `{1,…,X}⁴` is `≤ C * X² * log X`. -/
def B23WeylHuaLemmaK2Bound (C : ℝ) : Prop :=
  ∀ X : ℕ, 2 ≤ X →
    let S := (Finset.Icc 1 X ×ˢ Finset.Icc 1 X ×ˢ Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter
      (fun t => t.1 ^ 2 + t.2.1 ^ 2 = t.2.2.1 ^ 2 + t.2.2.2 ^ 2)
    (S.card : ℝ) ≤ C * (X : ℝ) ^ 2 * Real.log (X : ℝ)

open Finset

private abbrev HuaQuad := ℕ × ℕ × ℕ × ℕ

private def huaBox (X : ℕ) : Finset HuaQuad :=
  Icc 1 X ×ˢ Icc 1 X ×ˢ Icc 1 X ×ˢ Icc 1 X

private def huaSolutions (X : ℕ) : Finset HuaQuad :=
  (huaBox X).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 = t.2.2.1 ^ 2 + t.2.2.2 ^ 2)

private def huaCanonical (X : ℕ) : Finset HuaQuad :=
  (huaSolutions X).filter (fun t =>
    t.2.2.1 < t.1 ∧ t.2.1 < t.2.2.2 ∧ t.1-t.2.2.1 < t.2.2.2-t.2.1)

private theorem hua_factor {a b c d : ℕ} (hac : c ≤ a) (hbd : b ≤ d)
    (he : a^2 + b^2 = c^2 + d^2) :
    (a-c)*(a+c) = (d-b)*(d+b) := by
  have hf1 : (a-c)*(a+c) + c^2 = a^2 := by
    have hh : c + (a-c) = a := Nat.add_sub_of_le hac
    nlinarith only [congrArg (fun t : ℕ => t*a) hh, congrArg (fun t : ℕ => t*c) hh]
  have hf2 : (d-b)*(d+b) + b^2 = d^2 := by
    have hh : b + (d-b) = d := Nat.add_sub_of_le hbd
    nlinarith only [congrArg (fun t : ℕ => t*d) hh, congrArg (fun t : ℕ => t*b) hh]
  omega

private def huaG (t : HuaQuad) := (t.1-t.2.2.1).gcd (t.2.2.2-t.2.1)
private def huaU (t : HuaQuad) := (t.2.2.2-t.2.1) / huaG t
private def huaV (t : HuaQuad) := (t.1-t.2.2.1) / huaG t
private def huaH (t : HuaQuad) := (t.1+t.2.2.1) / huaU t

private theorem hua_code_properties (X a b c d : ℕ) (ht : (a,b,c,d) ∈ huaCanonical X) :
    let t : HuaQuad := (a,b,c,d)
    let u := huaU t
    let v := huaV t
    let g := huaG t
    let h := huaH t
    2 ≤ u ∧ u ≤ X ∧ 1 ≤ v ∧ v < u ∧ 1 ≤ g ∧ g ≤ X/u ∧ h/2 ≤ X/u ∧
    a-c = g*v ∧ d-b = g*u ∧ a+c = h*u ∧ d+b = h*v ∧
    h % 2 = (if u % 2 = 1 then (g*v) % 2 else (g*u) % 2) := by
  let t : HuaQuad := (a,b,c,d)
  let u := huaU t
  let v := huaV t
  let g := huaG t
  let h := huaH t
  change 2 ≤ u ∧ u ≤ X ∧ 1 ≤ v ∧ v < u ∧ 1 ≤ g ∧ g ≤ X/u ∧ h/2 ≤ X/u ∧
    a-c = g*v ∧ d-b = g*u ∧ a+c = h*u ∧ d+b = h*v ∧
    h % 2 = (if u % 2 = 1 then (g*v) % 2 else (g*u) % 2)
  simp only [huaCanonical, huaSolutions, huaBox, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc] at ht
  obtain ⟨⟨⟨⟨ha1, haX⟩, ⟨hb1, hbX⟩, ⟨hc1, hcX⟩, ⟨hd1, hdX⟩⟩, he⟩, hac,hbd,hlt⟩ := ht
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left (d-b) (show 0 < a-c by omega)
  have hrv : a-c = g*v := by
    exact ((Nat.mul_comm ..).trans (Nat.div_mul_cancel (Nat.gcd_dvd_left (a-c) (d-b)))).symm
  have hru : d-b = g*u := by
    exact ((Nat.mul_comm ..).trans (Nat.div_mul_cancel (Nat.gcd_dvd_right (a-c) (d-b)))).symm
  have hv0 : 0 < v := by
    by_contra! h
    have hv : v = 0 := by omega
    rw [hv, mul_zero] at hrv
    omega
  have hvu : v < u := by
    apply (Nat.mul_lt_mul_left hg0).mp
    rwa [← hrv, ← hru]
  have hu0 : 0 < u := hv0.trans hvu
  have hcop : u.Coprime v := (Nat.coprime_div_gcd_div_gcd hg0).symm
  have hprod := hua_factor (Nat.le_of_lt hac) (Nat.le_of_lt hbd) he
  rw [hrv, hru, Nat.mul_assoc, Nat.mul_assoc] at hprod
  have hmul : v*(a+c) = u*(d+b) := Nat.eq_of_mul_eq_mul_left hg0 hprod
  have hsdvd : u ∣ a+c := hcop.dvd_of_dvd_mul_left ⟨d+b, hmul⟩
  have hsu : a+c = h*u := (Nat.div_mul_cancel hsdvd).symm
  have hsv : d+b = h*v := by
    rw [hsu, show v*(h*u) = u*(h*v) by ring] at hmul
    exact (Nat.eq_of_mul_eq_mul_left hu0 hmul).symm
  have hgU : g*u ≤ X := by rw [← hru]; omega
  have huX : u ≤ X := by nlinarith only [hgU, Nat.mul_le_mul_right u hg0]
  have hgX : g ≤ X/u := (Nat.le_div_iff_mul_le hu0).mpr hgU
  have hhU : h*u ≤ 2*X := by rw [← hsu]; omega
  have hhX : h/2 ≤ X/u := by
    apply (Nat.le_div_iff_mul_le hu0).mpr
    have hh2 : 2*(h/2) ≤ h := by omega
    have hh2' := Nat.mul_le_mul_right u hh2
    nlinarith only [hhU, hh2']
  have hpar : h%2 = if u%2=1 then (g*v)%2 else (g*u)%2 := by
    by_cases hodd : u%2=1
    · rw [ite_eq_left hodd, ← hrv]
      have hmod := congrArg (fun x : ℕ => x%2) hsu
      simp only [Nat.mul_mod, hodd, mul_one, Nat.mod_mod] at hmod
      omega
    · have hu2 : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
      have hv2 : v%2=1 := by
        by_contra! hno
        have hv2 : 2 ∣ v := Nat.dvd_of_mod_eq_zero (by omega)
        have hdvd := Nat.dvd_gcd hu2 hv2
        rw [hcop.gcd_eq_one] at hdvd
        norm_num at hdvd
      rw [ite_eq_right hodd, ← hru]
      have hmod := congrArg (fun x : ℕ => x%2) hsv
      simp only [Nat.mul_mod, hv2, mul_one, Nat.mod_mod] at hmod
      omega
  exact ⟨by omega,huX,hv0,hvu,hg0,hgX,hhX,hrv,hru,hsu,hsv,hpar⟩

private abbrev HuaCode := Σ _ : ℕ, ℕ × ℕ × ℕ

private def huaCode (t : HuaQuad) : HuaCode := ⟨huaU t, huaV t, huaG t, huaH t / 2⟩

private def huaCodes (X : ℕ) : Finset HuaCode :=
  (Icc 2 X).sigma (fun u => Icc 1 (u-1) ×ˢ Icc 1 (X/u) ×ˢ range (X/u+1))

private theorem huaCanonical_count (X : ℕ) :
    (huaCanonical X).card ≤ ∑ u ∈ Icc 2 X, (u-1) * (X/u) * (X/u+1) := by
  have hcard : (huaCodes X).card = ∑ u ∈ Icc 2 X, (u-1) * (X/u) * (X/u+1) := by
    rw [huaCodes, Finset.card_sigma]
    simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Finset.card_range, Nat.mul_assoc]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn huaCode
  · rintro ⟨a,b,c,d⟩ ht
    obtain ⟨hu2,huX,hv1,hvu,hg1,hgX,hhX,_⟩ := hua_code_properties X a b c d ht
    simp only [huaCode, huaCodes, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc,
      Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hu2,huX⟩,⟨hv1,by omega⟩,⟨hg1,hgX⟩,by omega⟩
  · rintro ⟨a,b,c,d⟩ ht ⟨a',b',c',d'⟩ ht' he
    let t : HuaQuad := (a,b,c,d)
    let t' : HuaQuad := (a',b',c',d')
    obtain ⟨_,_,_,_,_,_,_,hrv,hru,hsu,hsv,hpar⟩ := hua_code_properties X a b c d ht
    obtain ⟨_,_,_,_,_,_,_,hrv',hru',hsu',hsv',hpar'⟩ := hua_code_properties X a' b' c' d' ht'
    change huaCode t = huaCode t' at he
    have he' := congrArg (fun z : HuaCode => (z.1,z.2)) he
    change (huaU t,huaV t,huaG t,huaH t/2) = (huaU t',huaV t',huaG t',huaH t'/2) at he'
    simp only [Prod.mk.injEq] at he'
    obtain ⟨heu,hev,heg,heh⟩ := he'
    change huaH t%2 = (if huaU t%2=1 then (huaG t*huaV t)%2 else (huaG t*huaU t)%2) at hpar
    change huaH t'%2 = (if huaU t'%2=1 then (huaG t'*huaV t')%2 else (huaG t'*huaU t')%2) at hpar'
    have hr : huaH t % 2 = huaH t' % 2 := by rwa [heu,hev,heg,← hpar'] at hpar
    have hh : huaH t = huaH t' := by omega
    have hr1 : a-c = a'-c' := by
      change a-c = huaG t*huaV t at hrv
      rw [hrv, heg, hev]
      exact hrv'.symm
    have hr2 : d-b = d'-b' := by
      change d-b = huaG t*huaU t at hru
      rw [hru, heg, heu]
      exact hru'.symm
    have hs1 : a+c = a'+c' := by
      change a+c = huaH t*huaU t at hsu
      rw [hsu, hh, heu]
      exact hsu'.symm
    have hs2 : d+b = d'+b' := by
      change d+b = huaH t*huaV t at hsv
      rw [hsv, hh, hev]
      exact hsv'.symm
    have hsign := (Finset.mem_filter.mp ht).2
    have hsign' := (Finset.mem_filter.mp ht').2
    change c<a ∧ b<d ∧ _ at hsign
    change c'<a' ∧ b'<d' ∧ _ at hsign'
    simp only [Prod.mk.injEq]
    omega

private def huaSwapSides : HuaQuad ≃ HuaQuad :=
  { toFun := fun t => (t.2.2.1,t.2.2.2,t.1,t.2.1)
    invFun := fun t => (t.2.2.1,t.2.2.2,t.1,t.2.1)
    left_inv := by rintro ⟨a,b,c,d⟩; rfl
    right_inv := by rintro ⟨a,b,c,d⟩; rfl }

private def huaReverse : HuaQuad ≃ HuaQuad :=
  { toFun := fun t => (t.2.2.2,t.2.2.1,t.2.1,t.1)
    invFun := fun t => (t.2.2.2,t.2.2.1,t.2.1,t.1)
    left_inv := by rintro ⟨a,b,c,d⟩; rfl
    right_inv := by rintro ⟨a,b,c,d⟩; rfl }

private def huaDiagOne : ℕ × ℕ ↪ HuaQuad :=
  ⟨fun t => (t.1,t.2,t.1,t.2), by rintro ⟨a,b⟩ ⟨c,d⟩ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1⟩

private def huaDiagTwo : ℕ × ℕ ↪ HuaQuad :=
  ⟨fun t => (t.1,t.2,t.2,t.1), by rintro ⟨a,b⟩ ⟨c,d⟩ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1⟩

private def huaDiagonals (X : ℕ) : Finset HuaQuad :=
  ((Icc 1 X ×ˢ Icc 1 X).map huaDiagOne) ∪ ((Icc 1 X ×ˢ Icc 1 X).map huaDiagTwo)

private def huaPositiveCover (X : ℕ) : Finset HuaQuad :=
  huaCanonical X ∪ (huaCanonical X).map huaReverse.toEmbedding

private theorem hua_positive_cover {X a b c d : ℕ} (ht : (a,b,c,d) ∈ huaSolutions X)
    (hac : c < a) : (a,b,c,d) ∈ huaDiagonals X ∪ huaPositiveCover X := by
  obtain ⟨hbox,he⟩ := Finset.mem_filter.mp ht
  change a^2+b^2 = c^2+d^2 at he
  have hbd : b < d := by nlinarith only [he, Nat.pow_lt_pow_left hac (by decide : 2 ≠ 0)]
  rcases lt_trichotomy (a-c) (d-b) with hlt|hEq|hgt
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl
      (Finset.mem_filter.mpr ⟨ht,hac,hbd,hlt⟩))))
  · have heqS := hua_factor hac.le hbd.le he
    rw [hEq] at heqS
    have hs : a+c = d+b := Nat.eq_of_mul_eq_mul_left (by omega : 0 < d-b) heqS
    have ha : a=d := by omega
    have hc : c=b := by omega
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_map.mpr
    refine ⟨(a,b), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hbox).1,
        (Finset.mem_product.mp (Finset.mem_product.mp hbox).2).1⟩
    · change (a,b,b,a) = (a,b,c,d)
      rw [ha,hc]
  · apply Finset.mem_union.mpr
    right
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_map.mpr
    refine ⟨(d,c,b,a), Finset.mem_filter.mpr ⟨?_,hbd,hac,hgt⟩, rfl⟩
    apply Finset.mem_filter.mpr
    simp only [huaBox, Finset.mem_product] at hbox ⊢
    obtain ⟨ha,hb,hc,hd⟩ := hbox
    exact ⟨⟨hd,hc,hb,ha⟩, by omega⟩

private theorem hua_total_count (X : ℕ) :
    (huaSolutions X).card ≤ 2*X^2 + 4*(huaCanonical X).card := by
  have hc : huaSolutions X ⊆ huaDiagonals X ∪
      (huaPositiveCover X ∪ (huaPositiveCover X).map huaSwapSides.toEmbedding) := by
    rintro ⟨a,b,c,d⟩ ht
    rcases lt_trichotomy c a with hlt|heq|hgt
    · rcases Finset.mem_union.mp (hua_positive_cover ht hlt) with h|h
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl h)))
    · have hbox := (Finset.mem_filter.mp ht).1
      have he := (Finset.mem_filter.mp ht).2
      change a^2+b^2 = c^2+d^2 at he
      rw [heq] at he
      have hbd : b=d := by nlinarith only [he, sq_eq_sq₀ (Nat.zero_le b) (Nat.zero_le d)]
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      left
      exact Finset.mem_map.mpr ⟨(a,b),
        Finset.mem_product.mpr ⟨(Finset.mem_product.mp hbox).1,
          (Finset.mem_product.mp (Finset.mem_product.mp hbox).2).1⟩, by
            change (a,b,a,b) = (a,b,c,d)
            rw [heq,hbd]⟩
    · have hsw : (c,d,a,b) ∈ huaSolutions X := by
        obtain ⟨hbox,he⟩ := Finset.mem_filter.mp ht
        apply Finset.mem_filter.mpr
        simp only [huaBox, Finset.mem_product] at hbox ⊢
        obtain ⟨ha,hb,hc,hd⟩ := hbox
        exact ⟨⟨hc,hd,ha,hb⟩,he.symm⟩
      rcases Finset.mem_union.mp (hua_positive_cover hsw hgt) with h|h
      · apply Finset.mem_union.mpr
        left
        rcases Finset.mem_union.mp h with h|h
        · obtain ⟨⟨u,v⟩,huv,ee⟩ := Finset.mem_map.mp h
          change (u,v,u,v) = (c,d,a,b) at ee
          exact False.elim (by simp only [Prod.mk.injEq] at ee; omega)
        · obtain ⟨⟨u,v⟩,huv,ee⟩ := Finset.mem_map.mp h
          change (u,v,v,u) = (c,d,a,b) at ee
          simp only [Prod.mk.injEq] at ee
          apply Finset.mem_union.mpr
          right
          refine Finset.mem_map.mpr ⟨(v,u), ?_, ?_⟩
          · simpa only [Finset.mem_product, and_comm] using huv
          · change (v,u,u,v) = (a,b,c,d)
            simp only [Prod.mk.injEq]
            omega
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
          (Or.inr (Finset.mem_map.mpr ⟨(c,d,a,b),h,rfl⟩))))
  have hd : (huaDiagonals X).card ≤ 2*X^2 := by
    unfold huaDiagonals
    refine (Finset.card_union_le _ _).trans_eq ?_
    simp only [Finset.card_map, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    ring
  have hp : (huaPositiveCover X).card ≤ 2*(huaCanonical X).card := by
    unfold huaPositiveCover
    simpa only [Finset.card_map, two_mul] using (Finset.card_union_le
      (huaCanonical X) ((huaCanonical X).map huaReverse.toEmbedding))
  refine (Finset.card_le_card hc).trans ((Finset.card_union_le _ _).trans ?_)
  have hpp : (huaPositiveCover X ∪ (huaPositiveCover X).map huaSwapSides.toEmbedding).card ≤
      (huaPositiveCover X).card + (huaPositiveCover X).card := by
    simpa only [Finset.card_map] using (Finset.card_union_le (huaPositiveCover X)
      ((huaPositiveCover X).map huaSwapSides.toEmbedding))
  omega

private theorem hua_cubic_count (X : ℕ) : (huaSolutions X).card ≤ X^3 := by
  have hcard : (Icc 1 X ×ˢ Icc 1 X ×ˢ Icc 1 X).card = X^3 := by
    simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    ring
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun t : HuaQuad => (t.1,t.2.1,t.2.2.1))
  · rintro ⟨a,b,c,d⟩ h
    have hb := (Finset.mem_filter.mp h).1
    simp only [huaBox, Finset.mem_product] at hb ⊢
    exact Finset.mem_product.mpr ⟨hb.1,Finset.mem_product.mpr ⟨hb.2.1,hb.2.2.1⟩⟩
  · rintro ⟨a,b,c,d⟩ ht ⟨a',b',c',d'⟩ ht' e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    have h := (Finset.mem_filter.mp ht).2
    have h' := (Finset.mem_filter.mp ht').2
    change a^2+b^2 = c^2+d^2 at h
    change a^2+b^2 = c^2+d'^2 at h'
    have hd : d=d' := (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (by omega)
    rw [hd]

private theorem hua_harmonic_bound {X : ℕ} (hX : 2 ≤ X) :
    ∑ u ∈ Icc 2 X, (u : ℝ)⁻¹ ≤ Real.log X := by
  have hh := harmonic_le_one_add_log X
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  have h : Icc 1 X = insert 1 (Icc 2 X) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h, Finset.sum_insert (by simp)] at hh
  simp only [Nat.cast_one, inv_one] at hh
  linarith

private theorem hua_canonical_log_bound_13 {X : ℕ} (hX : 13 ≤ X) :
    (huaCanonical X).card ≤ (X : ℝ)^2 * Real.log X + (7/16 : ℝ) * X^2 := by
  have hX2 : 2 ≤ X := by omega
  have hb := huaCanonical_count X
  have hb' : ((huaCanonical X).card : ℝ) ≤
      ∑ u ∈ Icc 2 X, ((u-1 : ℕ) : ℝ) * ((X/u : ℕ) : ℝ) * ((X/u : ℕ) + 1) := by
    exact_mod_cast hb
  have hterm (u : ℕ) (hu : u ∈ Icc 2 X) :
      ((u-1 : ℕ) : ℝ) * ((X/u : ℕ) : ℝ) * ((X/u : ℕ) + 1) ≤
        (X : ℝ)^2 / u + X - (X : ℝ)^2 / (u : ℝ)^2 := by
    have hu2 := (Finset.mem_Icc.mp hu).1
    have hu0 : 0 < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
    have hdiv : ((X/u : ℕ) : ℝ) ≤ (X : ℝ) / u := by
      refine (le_div_iff₀ hu0).mpr ?_
      exact_mod_cast Nat.div_mul_le_self X u
    calc
      _ ≤ ((u:ℝ)-1) * ((X:ℝ)/u) * ((X:ℝ)/u+1) := by
        have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
        have hsub := sub_nonneg.mpr hu1
        have hd0 : 0 ≤ (X:ℝ)/u := div_nonneg (Nat.cast_nonneg _) hu0.le
        have hmul := mul_nonneg hsub hd0
        rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
        gcongr
      _ = (X:ℝ)^2/u+X-(X:ℝ)^2/(u:ℝ)^2-(X:ℝ)/u := by
        field_simp
        ring
      _ ≤ _ := sub_le_self _ (div_nonneg (Nat.cast_nonneg _) hu0.le)
  let J : Finset ℕ := {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13}
  have hJ : J ⊆ Icc 2 X := by
    intro j hj
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hs0 : (9/16 : ℝ) ≤ ∑ j ∈ J, ((j : ℝ)^2)⁻¹ := by
    norm_num [J, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]
  have hs1 : (9/16 : ℝ) ≤ ∑ j ∈ Icc 2 X, ((j : ℝ)^2)⁻¹ :=
    hs0.trans (Finset.sum_le_sum_of_subset_of_nonneg hJ (fun j _ _ => by positivity))
  have hs2 := mul_le_mul_of_nonneg_left hs1 (sq_nonneg (X : ℝ))
  have hsum := Finset.sum_le_sum hterm
  refine hb'.trans (hsum.trans ?_)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [div_eq_mul_inv, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hcard : (↑(X + 1 - 2 : ℕ) : ℝ) ≤ X := by exact_mod_cast (by omega : X+1-2 ≤ X)
  have hh := mul_le_mul_of_nonneg_left (hua_harmonic_bound hX2) (sq_nonneg (X:ℝ))
  have hi := mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg X : (0:ℝ) ≤ X)
  nlinarith only [hh, hi, hs2]

theorem target_bound : B23WeylHuaLemmaK2Bound (11 / 2) := by
  intro X hX
  change ((huaSolutions X).card : ℝ) ≤ _
  by_cases hlarge : 13 ≤ X
  · have hlog : (5/2 : ℝ) ≤ Real.log X := by
      have hXr : (13 : ℝ) ≤ X := by exact_mod_cast hlarge
      have h0 := Real.log_le_log (show 0 < (25/2 : ℝ) by norm_num)
        (show (25/2:ℝ) ≤ X by linarith)
      rw [Real.log_div (by norm_num : (25:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
        show (25:ℝ) = 5^2 by norm_num, Real.log_pow] at h0
      norm_num at h0
      linarith only [h0,Real.log_five_gt_d9,Real.log_two_lt_d9]
    have h := hua_canonical_log_bound_13 hlarge
    have hb : ((huaSolutions X).card : ℝ) ≤ 2*(X:ℝ)^2 + 4*((huaCanonical X).card : ℝ) := by
      exact_mod_cast hua_total_count X
    have hh := mul_le_mul_of_nonneg_left hlog (sq_nonneg (X:ℝ))
    nlinarith only [h,hb,hh]
  · have hb : ((huaSolutions X).card : ℝ) ≤ (X:ℝ)^3 := by exact_mod_cast hua_cubic_count X
    have hX12 : (X:ℝ) ≤ 12 := by exact_mod_cast (by omega : X ≤ 12)
    have hlog : (X:ℝ) ≤ (11 / 2 : ℝ) * Real.log X := by
      by_cases h3 : X ≤ 3
      · have hr : (X:ℝ) ≤ 3 := by exact_mod_cast h3
        have h2r : (2:ℝ) ≤ X := by exact_mod_cast hX
        have h := Real.log_le_log (by norm_num : (0:ℝ)<2) h2r
        linarith only [hr,h,Real.log_two_gt_d9]
      by_cases h8 : X ≤ 8
      · have hr : (X:ℝ) ≤ 8 := by exact_mod_cast h8
        have h4r : (4:ℝ) ≤ X := by exact_mod_cast (by omega : 4 ≤ X)
        have h := Real.log_le_log (by norm_num : (0:ℝ)<4) h4r
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h
        norm_num at h
        have h9 : (X:ℝ) ≤ 7 ∨ X = 8 := by
          by_cases p : X = 8
          · exact Or.inr p
          · exact Or.inl (by exact_mod_cast (show X ≤ 7 by omega))
        rcases h9 with h7 | he
        · linarith only [h7,h,Real.log_two_gt_d9]
        · subst X
          change (8:ℝ) ≤ 11/2 * Real.log 8
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
          linarith only [Real.log_two_gt_d9]
      · have h9r : (9:ℝ) ≤ X := by exact_mod_cast (by omega : 9 ≤ X)
        have h := Real.log_le_log (by norm_num : (0:ℝ)<9) h9r
        rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.log_pow] at h
        norm_num at h
        linarith only [hX12,h,Real.log_three_gt_d9]
    have hh := mul_le_mul_of_nonneg_left hlog (sq_nonneg (X:ℝ))
    nlinarith only [hb,hh]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
