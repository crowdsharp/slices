import AmbidextrousSofaDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

namespace AmbidextrousSofaDag.AxisRectangleSubUnitAreaEliminator

private theorem strip_width {a b c d u v k : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, u*x + v*y + k ∈ Set.Icc 0 1) :
    |u| *(b-a) + |v| *(d-c) ≤ 1 := by
  have hac := h a ⟨le_rfl, hab⟩ c ⟨le_rfl, hcd⟩
  have had := h a ⟨le_rfl, hab⟩ d ⟨hcd, le_rfl⟩
  have hbc := h b ⟨hab, le_rfl⟩ c ⟨le_rfl, hcd⟩
  have hbd := h b ⟨hab, le_rfl⟩ d ⟨hcd, le_rfl⟩
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hu, abs_of_nonneg hv]; linarith only [hac.1, hbd.2]
  · rw [abs_of_nonneg hu, abs_of_nonpos hv]; linarith only [had.1, hbc.2]
  · rw [abs_of_nonpos hu, abs_of_nonneg hv]; linarith only [hbc.1, had.2]
  · rw [abs_of_nonpos hu, abs_of_nonpos hv]; linarith only [hbd.1, hac.2]

private theorem trig_norm (t : ℝ) : |Real.sin t| ^ 2 + |Real.cos t| ^ 2 = 1 := by
  rw [sq_abs, sq_abs, Real.sin_sq_add_cos_sq]

private theorem long_side_angle {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u^2 + v^2 = 1) (hz : Real.sqrt 2 < z) (hw : v*z ≤ 1) : v < u := by
  by_contra! huv
  have hq : 0 < Real.sqrt 2 / 2 := by positivity
  have hsq : (Real.sqrt 2 / 2)^2 = 1/2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hvq : Real.sqrt 2 / 2 ≤ v := by
    apply (sq_le_sq₀ hq.le hv).mp
    rw [hsq]
    nlinarith only [h, mul_self_le_mul_self hu huv]
  have hproduct : (Real.sqrt 2 / 2) * Real.sqrt 2 = 1 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hzpos : 0 ≤ z := (Real.sqrt_nonneg 2).trans hz.le
  exact (not_lt_of_ge hw) (hproduct ▸
    (mul_lt_mul_of_pos_left hz hq).trans_le (mul_le_mul_of_nonneg_right hvq hzpos))

private theorem diagonal_area {a b c d co si tx ty : ℝ} (hab : a < b) (hcd : c < d)
    (hco : |co| = Real.sqrt 2 / 2) (hsi : |si| = Real.sqrt 2 / 2)
    (hf : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
      ((co*x-si*y+tx ≤ 1) ∧ (si*x+co*y+ty ≤ 1)) ∧
        (0 ≤ co*x-si*y+tx ∨ 0 ≤ si*x+co*y+ty)) : (b-a)*(d-c) ≤ 1 := by
  let q := Real.sqrt 2 / 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hx : (a+b)/2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hy : (c+d)/2 ∈ Set.Icc c d := ⟨by linarith, by linarith⟩
  have hac := hf a ⟨le_rfl, hab.le⟩ c ⟨le_rfl, hcd.le⟩
  have had := hf a ⟨le_rfl, hab.le⟩ d ⟨hcd.le, le_rfl⟩
  have hbc := hf b ⟨hab.le, le_rfl⟩ c ⟨le_rfl, hcd.le⟩
  have hbd := hf b ⟨hab.le, le_rfl⟩ d ⟨hcd.le, le_rfl⟩
  have bound : q*((b-a)/2 + (d-c)) ≤ 1 ∨ q*((b-a) + (d-c)/2) ≤ 1 := by
    rcases abs_eq (show 0 ≤ q from hq.le) |>.mp hco with rfl | rfl <;>
      rcases abs_eq (show 0 ≤ q from hq.le) |>.mp hsi with rfl | rfl
    · right
      rcases (hf a ⟨le_rfl, hab.le⟩ _ hy).2 with hl | hl
      · linarith only [hl, hbc.1.1]
      · linarith only [hl, hbd.1.2]
    · left
      rcases (hf _ hx c ⟨le_rfl, hcd.le⟩).2 with hl | hl
      · linarith only [hl, hbd.1.1]
      · linarith only [hl, had.1.2]
    · left
      rcases (hf _ hx d ⟨hcd.le, le_rfl⟩).2 with hl | hl
      · linarith only [hl, hac.1.1]
      · linarith only [hl, hbc.1.2]
    · right
      rcases (hf b ⟨hab.le, le_rfl⟩ _ hy).2 with hl | hl
      · linarith only [hl, had.1.1]
      · linarith only [hl, hac.1.2]
  have hsq (z : ℝ) (hz : 0 ≤ z) (h : q*z ≤ 1) : z^2 ≤ 2 := by
    have hprod : q * Real.sqrt 2 = 1 := by
      dsimp [q]
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hle : z ≤ Real.sqrt 2 := le_of_mul_le_mul_left (h.trans_eq hprod.symm) hq
    simpa only [← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using mul_self_le_mul_self hz hle
  rcases bound with h | h
  · nlinarith only [hsq _ (by linarith) h, sq_nonneg ((b-a)/2 - (d-c))]
  · nlinarith only [hsq _ (by linarith) h, sq_nonneg ((b-a) - (d-c)/2)]

theorem rect_sofa_sub1645_ok : Specs.AxisRectangleSubUnitAreaEliminatorSpec := by
  intro a b c d hab hcd
  dsimp
  rintro ⟨θ, tx, ty, hθ, _, _, hstart, hend, hfit⟩
  let z (x y : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then x else y
  have hz (x y : ℝ) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc c d) :
      a ≤ z x y 0 ∧ z x y 0 ≤ b ∧ c ≤ z x y 1 ∧ z x y 1 ≤ d := by
    simp [z, hx.1, hx.2, hy.1, hy.2]
  have h0 : |Real.sin (θ 0)| *(b-a) + |Real.cos (θ 0)| *(d-c) ≤ 1 :=
    strip_width hab.le hcd.le fun x hx y hy => by
      have h := (hstart (z x y) (hz x y hx hy)).2
      simpa [z] using h
  have h1 : |Real.cos (θ 1)| *(b-a) + |Real.sin (θ 1)| *(d-c) ≤ 1 := by
    have h := strip_width (u := Real.cos (θ 1)) (v := -Real.sin (θ 1)) (k := tx 1)
      hab.le hcd.le fun x hx y hy => by
        have h := hend (z x y) (hz x y hx hy)
        simpa [z, sub_eq_add_neg, neg_mul] using And.intro h.1 h.2.1
    simpa only [abs_neg] using h
  have hw : 0 ≤ b-a := sub_nonneg.mpr hab.le
  have hh : 0 ≤ d-c := sub_nonneg.mpr hcd.le
  have hmin : b-a ≤ 1 ∨ d-c ≤ 1 := by
    by_contra! h
    obtain ⟨hw', hh'⟩ := h
    let s := |Real.sin (θ 0)|
    let k := |Real.cos (θ 0)|
    have hs : 0 ≤ s := abs_nonneg _
    have hk : 0 ≤ k := abs_nonneg _
    have hnorm : s^2 + k^2 = 1 := trig_norm _
    have hsum : 1 ≤ s+k := (sq_le_sq₀ zero_le_one (add_nonneg hs hk)).mp (by
      nlinarith only [hnorm, mul_nonneg hs hk])
    change s*(b-a) + k*(d-c) ≤ 1 at h0
    by_cases hz : s = 0
    · have hk' : 0 < k := by linarith
      nlinarith only [h0, hsum, mul_nonneg hs (sub_nonneg.mpr hw'.le),
        mul_pos hk' (sub_pos.mpr hh')]
    · nlinarith only [h0, hsum, mul_pos (lt_of_le_of_ne hs (Ne.symm hz)) (sub_pos.mpr hw'),
        mul_nonneg hk (sub_nonneg.mpr hh'.le)]
  have area : (b-a)*(d-c) ≤ (1645/1000 : ℝ) := by
    by_cases hl : Real.sqrt 2 < b-a ∨ Real.sqrt 2 < d-c
    · let f (t : ℝ) := |Real.sin (θ t)| - |Real.cos (θ t)|
      have hf : Continuous f := (Real.continuous_sin.comp hθ).abs.sub (Real.continuous_cos.comp hθ).abs
      have hsign : 0 ∈ Set.Icc (f 0) (f 1) ∨ 0 ∈ Set.Icc (f 1) (f 0) := by
        rcases hl with hl | hl
        · left
          have hs := long_side_angle (abs_nonneg _) (abs_nonneg _) (by rw [add_comm]; exact trig_norm (θ 0))
            hl (show |Real.sin (θ 0)| *(b-a) ≤ 1 from le_trans (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hh)) h0)
          have he := long_side_angle (abs_nonneg _) (abs_nonneg _) (trig_norm (θ 1))
            hl (show |Real.cos (θ 1)| *(b-a) ≤ 1 from le_trans (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hh)) h1)
          exact ⟨sub_nonpos.mpr hs.le, sub_nonneg.mpr he.le⟩
        · right
          have hs := long_side_angle (abs_nonneg _) (abs_nonneg _) (trig_norm (θ 0))
            hl (show |Real.cos (θ 0)| *(d-c) ≤ 1 from le_trans (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) hw)) h0)
          have he := long_side_angle (abs_nonneg _) (abs_nonneg _) (by rw [add_comm]; exact trig_norm (θ 1))
            hl (show |Real.sin (θ 1)| *(d-c) ≤ 1 from le_trans (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) hw)) h1)
          exact ⟨sub_nonpos.mpr he.le, sub_nonneg.mpr hs.le⟩
      obtain ⟨t, ht, hft⟩ : 0 ∈ f '' Set.Icc 0 1 := by
        rcases hsign with h | h
        · exact intermediate_value_Icc zero_le_one hf.continuousOn h
        · exact intermediate_value_Icc' zero_le_one hf.continuousOn h
      have heq : |Real.sin (θ t)| = |Real.cos (θ t)| := sub_eq_zero.mp hft
      have hco : |Real.cos (θ t)| = Real.sqrt 2 / 2 := by
        apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
        have hn := trig_norm (θ t)
        rw [heq] at hn
        nlinarith only [hn, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h := diagonal_area hab hcd hco (heq.trans hco) (tx := tx t) (ty := ty t) fun x hx y hy => by
        have h := hfit t ht (z x y) (hz x y hx hy)
        simp only [z, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] at h
        rcases h with h | h
        · exact ⟨⟨h.1.trans zero_le_one, h.2.2⟩, Or.inr h.2.1⟩
        · exact ⟨⟨h.2.1, h.2.2⟩, Or.inl h.1⟩
      linarith
    · push Not at hl
      have hs : Real.sqrt 2 ≤ (1645/1000 : ℝ) := by
        apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      rcases hmin with h | h
      · exact (mul_le_mul h hl.2 hh zero_le_one).trans (by simpa using hs)
      · exact (mul_le_mul hl.1 h hh (Real.sqrt_nonneg _)).trans (by simpa using hs)
  have hbox : {p : Fin 2 → ℝ | a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d} =
      Set.Icc (z a c) (z b d) := by
    ext p
    simp [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, z, and_assoc, and_left_comm]
  have hle : z a c ≤ z b d := by
    intro i
    by_cases h : i = 0 <;> simp [z, h, hab.le, hcd.le]
  rw [hbox, Real.volume_Icc_pi_toReal hle, Fin.prod_univ_two]
  simpa [z] using area

end AmbidextrousSofaDag.AxisRectangleSubUnitAreaEliminator
