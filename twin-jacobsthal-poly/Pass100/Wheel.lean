import Pass99.QuotientWheel

namespace Subcubic.Pass100
open Oppermann Finset Wheel210

/-- Uniform discrepancy and the prime factors a sifted integer must avoid. -/
structure WheelBound (Q : ℕ) (d e : ℚ) : Prop where
  error : ∀ {A B : ℝ}, 0 ≤ A → A < B →
    |((openInterval Q A B).card : ℝ) - (d : ℝ)*(B-A)| ≤ (e : ℝ)
  coprime : ∀ {m : ℕ} {z : ℝ}, 100003 < z → Sifted z m → m.Coprime Q

theorem wheel210 : WheelBound 210 (8/35) (106/35) where
  error ha hab := by push_cast; exact open_interval_discrepancy_210 ha hab
  coprime hz hs := sifted_coprime_210 (by linarith only [hz]) hs

/-- Appending a new prime removes precisely the old-wheel multiples of that
prime. Rescaling their interval gives a discrepancy valid at both open ends. -/
theorem WheelBound.extend {Q q : ℕ} {d e : ℚ} (w : WheelBound Q d e)
    (hp : q.Prime) (hq : q.Coprime Q) (hlt : q ≤ 100003) :
    WheelBound (Q*q) (d*(1-1/q)) (2*e) where
  coprime hz hs := (w.coprime hz hs).mul_right
    (hp.coprime_iff_not_dvd.mpr (hs q hp ((by exact_mod_cast hlt : (q:ℝ)≤100003).trans_lt hz))).symm
  error := by
    intro A B ha hab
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
    have hpos : (0:ℝ)<q := by exact_mod_cast hp.pos
    have h₁ := abs_le.mp (w.error ha hab)
    have h₂ := abs_le.mp (w.error (div_nonneg ha hpos.le) ((div_lt_div_iff_of_pos_right hpos).mpr hab))
    rw [hcount,abs_le]; push_cast
    change _ ≤ (T.card:ℝ) - _ - _ ∧ (T.card:ℝ) - _ - _ ≤ _
    dsimp only [T]
    rw [show (d:ℝ)*(1-1/(q:ℝ))*(B-A) = d*(B-A)-d*(B/q-A/q) by ring]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem WheelBound.sifted_card {Q : ℕ} {d e : ℚ} (w : WheelBound Q d e)
    {A B z : ℝ} (ha : 0≤A) (hab : A<B) (hz : 100003<z) :
    ((siftedSet (openInterval 210 A B) z).card:ℝ) ≤ (d:ℝ)*(B-A)+(e:ℝ) := by
  classical
  have hsub : siftedSet (openInterval 210 A B) z ⊆ openInterval Q A B := by
    intro n hn
    obtain ⟨ht,hs⟩ := mem_filter.mp hn
    obtain ⟨hl,hu,_⟩ := (mem_openInterval ha (ha.trans_lt hab)).mp ht
    exact (mem_openInterval ha (ha.trans_lt hab)).mpr ⟨hl,hu,w.coprime hz hs⟩
  have hc : ((siftedSet (openInterval 210 A B) z).card:ℝ) ≤ ((openInterval Q A B).card:ℝ) := by
    exact_mod_cast card_le_card hsub
  linarith only [hc,(abs_le.mp (w.error ha hab)).2]

end Subcubic.Pass100
