import PiltzDivisorThreeDag.Specs
import Mathlib.Data.Finset.Sigma

open scoped Classical

namespace PiltzDivisorThreeDag.TernaryHyperbolaOrderedTriplesWitness


theorem ternary_hyperbola_triples_ok : PiltzDivisorThreeDag.Specs.TernaryHyperbolaOrderedTriplesWitnessSpec := by
  intro N _
  let P (n : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun ab => n % (ab.1 * ab.2) = 0)
  let D := (Finset.Icc 1 N).sigma P
  let T := (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
    (fun t : ℕ × ℕ × ℕ => t.1 * t.2.1 * t.2.2 ≤ N)
  change ∑ n ∈ Finset.Icc 1 N, (P n).card = T.card
  rw [← Finset.card_sigma]
  change D.card = T.card
  have hdata {q : Σ _ : ℕ, ℕ × ℕ} (hq : q ∈ D) :
      (1 ≤ q.1 ∧ q.1 ≤ N) ∧
        (1 ≤ q.2.1 ∧ q.2.1 ≤ q.1) ∧
        (1 ≤ q.2.2 ∧ q.2.2 ≤ q.1) ∧ q.2.1 * q.2.2 ∣ q.1 := by
    have hd := Finset.mem_sigma.mp hq
    have hp := Finset.mem_filter.mp hd.2
    have hab := Finset.mem_product.mp hp.1
    exact ⟨Finset.mem_Icc.mp hd.1, Finset.mem_Icc.mp hab.1, Finset.mem_Icc.mp hab.2,
      Nat.dvd_of_mod_eq_zero hp.2⟩
  let f (q : Σ _ : ℕ, ℕ × ℕ) : ℕ × ℕ × ℕ :=
    (q.2.1, q.2.2, q.1 / (q.2.1 * q.2.2))
  refine Finset.card_bij (fun q _ => f q) ?_ ?_ ?_
  · intro q hq
    obtain ⟨⟨hn, hnN⟩, ⟨ha, han⟩, ⟨hb, hbn⟩, hd⟩ := hdata hq
    have hp : 0 < q.2.1 * q.2.2 := Nat.mul_pos (by omega) (by omega)
    have hle := Nat.le_of_dvd (by omega : 0 < q.1) hd
    have hc : 1 ≤ q.1 / (q.2.1 * q.2.2) := Nat.div_pos hle hp
    have hcN := (Nat.div_le_self q.1 (q.2.1 * q.2.2)).trans hnN
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha, han.trans hnN⟩, Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hb, hbn.trans hnN⟩, Finset.mem_Icc.mpr ⟨hc, hcN⟩⟩⟩, ?_⟩
    change q.2.1 * q.2.2 * (q.1 / (q.2.1 * q.2.2)) ≤ N
    rwa [Nat.mul_div_cancel' hd]
  · rintro ⟨n,a,b⟩ hq ⟨m,c,d⟩ hr he
    have ha : a = c := congrArg Prod.fst he
    have hb : b = d := congrArg (fun p => p.2.1) he
    subst c
    subst d
    have hdiv : n / (a * b) = m / (a * b) := congrArg (fun p => p.2.2) he
    have h₁ : a * b ∣ n := (hdata hq).2.2.2
    have h₂ : a * b ∣ m := (hdata hr).2.2.2
    have hnm : n = m := by
      calc
        n = a * b * (n / (a * b)) := (Nat.mul_div_cancel' h₁).symm
        _ = a * b * (m / (a * b)) := congrArg _ hdiv
        _ = m := Nat.mul_div_cancel' h₂
    subst m
    rfl
  · rintro ⟨a,b,c⟩ hp
    have hm := Finset.mem_filter.mp hp
    obtain ⟨haN, hp'⟩ := Finset.mem_product.mp hm.1
    obtain ⟨hbN, hcN⟩ := Finset.mem_product.mp hp'
    have ha : 0 < a := (Finset.mem_Icc.mp haN).1
    have hb : 0 < b := (Finset.mem_Icc.mp hbN).1
    have hc : 0 < c := (Finset.mem_Icc.mp hcN).1
    let n := a * b * c
    have hn : 0 < n := Nat.mul_pos (Nat.mul_pos ha hb) hc
    have han : a ≤ n := (Nat.le_mul_of_pos_right a hb).trans (Nat.le_mul_of_pos_right _ hc)
    have hbn : b ≤ n := (Nat.le_mul_of_pos_left b ha).trans (Nat.le_mul_of_pos_right _ hc)
    have hmod : n % (a * b) = 0 := Nat.mod_eq_zero_of_dvd ⟨c, rfl⟩
    refine ⟨⟨n,a,b⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨hn, hm.2⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, han⟩,
          Finset.mem_Icc.mpr ⟨hb, hbn⟩⟩, hmod⟩⟩, ?_⟩
    change (a, b, a * b * c / (a * b)) = (a,b,c)
    rw [Nat.mul_div_cancel_left _ (Nat.mul_pos ha hb)]

end PiltzDivisorThreeDag.TernaryHyperbolaOrderedTriplesWitness
