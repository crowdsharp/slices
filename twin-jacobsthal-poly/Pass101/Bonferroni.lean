import Pass100.Family

namespace Subcubic.Pass101
open Wheel210 Pass100 Oppermann Finset

/-- Two-sided first- and second-order bounds on a partially sifted wheel.
The base estimate continues to bound the count after every deletion. -/
structure Bounds (Q : ℕ) (d e l u a b : ℚ) : Prop where
  coarse : ∀ {A B : ℝ}, 0≤A → A<B → ((openInterval Q A B).card:ℝ) ≤ d*(B-A)+e
  fine : ∀ {A B : ℝ}, 0≤A → A<B →
    (l:ℝ)*(B-A)-a ≤ ((openInterval Q A B).card:ℝ) ∧ ((openInterval Q A B).card:ℝ) ≤ u*(B-A)+b
  coprime : ∀ {n : ℕ} {z : ℝ}, 100003<z → Sifted z n → n.Coprime Q

theorem bounds_of_wheel {Q : ℕ} {d e : ℚ} (w : WheelBound Q d e) :
    Bounds Q d e d d e e where
  coarse ha hab := by linarith only [(abs_le.mp (w.error ha hab)).2]
  fine ha hab := by constructor <;> linarith only [(abs_le.mp (w.error ha hab)).1,(abs_le.mp (w.error ha hab)).2]
  coprime := w.coprime

theorem cut_card {Q q : ℕ} (hp : q.Prime) (hq : q.Coprime Q) {A B : ℝ}
    (ha : 0≤A) (hab : A<B) :
    ((openInterval (Q*q) A B).card : ℝ) = ((openInterval Q A B).card:ℝ) -
        ((openInterval Q (A/q) (B/q)).card : ℝ) := by
  classical
  let T := openInterval Q A B
  let F := T.filter (fun n => q ∣ n)
  have hid : openInterval (Q*q) A B = T \ F := by
    ext n
    simp only [T,F,mem_sdiff,mem_filter,mem_openInterval ha (ha.trans_lt hab),
      Nat.coprime_mul_iff_right]
    constructor
    · rintro ⟨hl,hu,hQ,hr⟩
      exact ⟨⟨hl,hu,hQ⟩,fun h => hp.coprime_iff_not_dvd.mp hr.symm h.2⟩
    · rintro ⟨h,hf⟩
      exact ⟨h.1,h.2.1,h.2.2,(hp.coprime_iff_not_dvd.mpr (fun hq => hf ⟨h,hq⟩)).symm⟩
  have hsub : F ⊆ T := filter_subset _ _
  have hcount : ((openInterval (Q*q) A B).card : ℝ) = (T.card:ℝ) -
      ((openInterval Q (A/q) (B/q)).card : ℝ) := by
    rw [hid,card_sdiff hsub,Nat.cast_sub (card_le_card hsub)]
    dsimp only [F,T]
    rw [open_multiple_filter_eq_image hp.pos hq ha hab,
      card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel hp.pos h)]
  exact hcount

theorem Bounds.step {Q q : ℕ} {d e l u a b l' u' : ℚ} (w : Bounds Q d e l u a b)
    (hp : q.Prime) (hq : q.Coprime Q) (hlt : q ≤ 100003)
    (hl : l' ≤ l-d/q) (hu : u-l/q ≤ u') :
    Bounds (Q*q) d e l' u' (a+e) (b+a) where
  coprime hz hs := (w.coprime hz hs).mul_right
    (hp.coprime_iff_not_dvd.mpr (hs q hp ((by exact_mod_cast hlt : (q:ℝ)≤100003).trans_lt hz))).symm
  coarse ha hab := by
    rw [cut_card hp hq ha hab]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (w.coarse ha hab)
  fine := by
    intro A B ha hab
    have hpos : (0:ℝ)<q := by exact_mod_cast hp.pos
    have ha' := div_nonneg ha hpos.le
    have hab' := (div_lt_div_iff_of_pos_right hpos).mpr hab
    obtain ⟨hl₁,hu₁⟩ := w.fine ha hab
    have hl₂ := (w.fine ha' hab').1
    have hu₂ := w.coarse ha' hab'
    have h₁ := (Rat.cast_le (K := ℝ)).mpr hl
    have h₂ := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at h₁ h₂
    have hh₁ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hab.le)
    have hh₂ := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hab.le)
    rw [cut_card hp hq ha hab]; push_cast
    simp only [div_eq_mul_inv] at hh₁ hh₂ hl₂ hu₂ ⊢
    constructor <;> linarith only [hh₁,hh₂,hl₁,hu₁,hl₂,hu₂]

structure Majorant where
  density : ℚ
  error : ℚ
  density_nonneg : 0 ≤ density
  error_nonneg : 0 ≤ error
  card : ∀ {A B z : ℝ}, 0≤A → A<B → 100003<z →
    ((siftedSet (openInterval 210 A B) z).card:ℝ) ≤ (density:ℝ)*(B-A)+error

def Bounds.majorant {Q : ℕ} {d e l u a b : ℚ} (w : Bounds Q d e l u a b)
    (hu : 0≤u) (hb : 0≤b) : Majorant where
  density := u
  error := b
  density_nonneg := hu
  error_nonneg := hb
  card := by
    intro A B z ha hab hz
    classical
    have hsub : siftedSet (openInterval 210 A B) z ⊆ openInterval Q A B := by
      intro n hn
      obtain ⟨ht,hs⟩ := mem_filter.mp hn
      obtain ⟨hl,hu,_⟩ := (mem_openInterval ha (ha.trans_lt hab)).mp ht
      exact (mem_openInterval ha (ha.trans_lt hab)).mpr ⟨hl,hu,w.coprime hz hs⟩
    exact (show ((siftedSet (openInterval 210 A B) z).card:ℝ) ≤ ((openInterval Q A B).card:ℝ)
      by exact_mod_cast card_le_card hsub).trans (w.fine ha hab).2

end Subcubic.Pass101
