import Goldbach.QSelbergBound
import Goldbach.CompactOverlap

/-! A finite cofactor lower bound for J. Each removed prime contributes
the factor 1+h(p); the cofactor remains coprime to the removed support. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogDP

theorem supportSum_insert_lower {P : Finset ℕ} {p : ℕ} (hp : p ∉ P)
    (hp1 : 1 ≤ p) {h : ℕ → ℝ} (hh : ∀ q ∈ P, 0 ≤ h q)
    {W : ℝ} (hW : 0 ≤ W) :
    (1+h p)*supportSum P h (W/(p : ℝ)) ≤ supportSum (insert p P) h W := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hm := supportSum_mono_cutoff hh (div_le_self hW hpR)
  rw [supportSum_insert hp (by omega)]
  nlinarith

theorem supportSum_union_cofactor_lower {d R : Finset ℕ} (hdR : Disjoint d R)
    (hp : ∀ p ∈ d ∪ R, 1 ≤ p) {h : ℕ → ℝ} (hh : ∀ p ∈ d ∪ R, 0 ≤ h p)
    {W : ℝ} (hW : 0 ≤ W) :
    (∏ p ∈ d, (1+h p))*supportSum R h (W/(∏ p ∈ d, (p : ℝ))) ≤
      supportSum (d ∪ R) h W := by
  induction d using Finset.induction_on generalizing W with
  | empty => simp
  | @insert p d hpd ih =>
    have hp1 : 1 ≤ p := hp p (by simp)
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have hp0 : (0 : ℝ) < p := by linarith
    have hdpR : Disjoint d R := hdR.mono_left (Finset.subset_insert p d)
    have hpnotR : p ∉ R := fun hm => Finset.disjoint_left.mp hdR (by simp) hm
    have hpnot : p ∉ d ∪ R := by simp [hpd, hpnotR]
    have hsub : d ∪ R ⊆ insert p d ∪ R :=
      Finset.union_subset_union (Finset.subset_insert p d) (Finset.Subset.refl R)
    have hi := ih hdpR (fun q hq => hp q (hsub hq)) (fun q hq => hh q (hsub hq))
      (div_nonneg hW hp0.le)
    have hscale := mul_le_mul_of_nonneg_left hi
      (show 0 ≤ 1+h p by have := hh p (by simp); linarith)
    rw [Finset.prod_insert hpd, Finset.prod_insert hpd, Finset.insert_union]
    calc
      _ = (1+h p)*((∏ q ∈ d, (1+h q))*supportSum R h
        ((W/(p : ℝ))/(∏ q ∈ d, (q : ℝ)))) := by rw [div_div]; ring
      _ ≤ (1+h p)*supportSum (d ∪ R) h (W/(p : ℝ)) := hscale
      _ ≤ _ := supportSum_insert_lower hpnot hp1 (fun q hq => hh q (hsub hq)) hW

theorem supportSum_cofactor_lower {P d : Finset ℕ} (hd : d ⊆ P)
    (hp : ∀ p ∈ P, 1 ≤ p) {h : ℕ → ℝ} (hh : ∀ p ∈ P, 0 ≤ h p)
    {W : ℝ} (hW : 0 ≤ W) :
    (∏ p ∈ d, (1+h p))*supportSum (P \ d) h (W/(∏ p ∈ d, (p : ℝ))) ≤
      supportSum P h W := by
  have he : d ∪ (P \ d) = P := Finset.union_sdiff_of_subset hd
  simpa only [he] using supportSum_union_cofactor_lower (d:=d) (R:=P \ d) Finset.disjoint_sdiff
    (fun p hp' => hp p (by simpa only [he] using hp'))
    (fun p hp' => hh p (by simpa only [he] using hp')) hW

end LogDP
namespace ArithmeticSupports

theorem divisorSum_cofactor_lower {P d : Finset ℕ} (hd : d ⊆ P)
    (hp : ∀ p ∈ P, p.Prime) {h : ℕ → ℝ} (hh : ∀ p ∈ P, 0 ≤ h p)
    {W : ℝ} (hW : 0 ≤ W) :
    (∏ p ∈ d, (1+h p))*divisorSum (P \ d) h (W/(primeProduct d : ℝ)) ≤
      divisorSum P h W := by
  rw [← supportSum_eq_divisorSum hp,
    ← supportSum_eq_divisorSum (fun p hp' => hp p (Finset.mem_sdiff.mp hp').1)]
  simpa only [primeProduct, Nat.cast_prod] using
    LogDP.supportSum_cofactor_lower hd (fun p hp' => (hp p hp').one_lt.le) hh hW

theorem goldbachV_eq_one_add_H (M : ℕ) {p : ℕ} (hp : 5 ≤ p) :
    goldbachV M p = 1+goldbachH M p := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hnu : (nu M p : ℝ) ≤ 2 := by exact_mod_cast (nu_bounds M p).2
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpn : (p : ℝ)-(nu M p : ℝ) ≠ 0 := by linarith
  simp only [goldbachV, goldbachH, if_pos hp]
  field_simp

theorem goldbach_cofactor_lower (M : ℕ) {P d : Finset ℕ} (hd : d ⊆ P)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 0 ≤ W) :
    (∏ p ∈ d, goldbachV M p)*divisorSum (P \ d) (goldbachH M) (W/(primeProduct d : ℝ)) ≤
      divisorSum P (goldbachH M) W := by
  have hv : (∏ p ∈ d, goldbachV M p) = ∏ p ∈ d, (1+goldbachH M p) :=
    Finset.prod_congr rfl (fun p hp => goldbachV_eq_one_add_H M (hP p (hd hp)).2)
  rw [hv]
  exact divisorSum_cofactor_lower hd (fun p hp => (hP p hp).1)
    (fun p _ => goldbachH_nonneg M p) hW

end ArithmeticSupports
end Goldbach
