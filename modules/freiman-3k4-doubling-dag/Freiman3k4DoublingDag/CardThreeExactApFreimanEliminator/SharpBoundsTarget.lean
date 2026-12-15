import Freiman3k4DoublingDag.Specs
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

open scoped Classical

namespace Freiman3k4DoublingDag.CardThreeExactApFreimanEliminator


theorem card_three_freiman_ok : Freiman3k4DoublingDag.Specs.CardThreeExactApFreimanEliminatorSpec := by
  classical
  intro A hA sumA hsum
  let e := A.orderEmbOfFin hA
  let a := e 0
  let b := e 1
  let c := e 2
  have hab : a < b := e.strictMono (by decide)
  have hbc : b < c := e.strictMono (by decide)
  have ha : a ∈ A := A.orderEmbOfFin_mem hA _
  have hb : b ∈ A := A.orderEmbOfFin_mem hA _
  have hc : c ∈ A := A.orderEmbOfFin_mem hA _
  have hmem {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) : x + y ∈ sumA :=
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  let T : Finset ℤ := {a + a, a + b, a + c, b + c, c + c}
  have hsub : T ⊆ sumA := by
    simp only [T, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hmem ha ha, hmem ha hb, hmem ha hc, hmem hb hc, hmem hc hc⟩
  have hcard : T.card = 5 := by
    simp (disch := simp only [Finset.mem_insert, Finset.mem_singleton]; omega) [T, Finset.card_insert_of_notMem]
  have hmid : b + b ∈ T := by
    by_contra hn
    have h := Finset.card_le_card (Finset.insert_subset (hmem hb hb) hsub)
    rw [Finset.card_insert_of_notMem hn, hcard] at h
    omega
  have hap : b + b = a + c := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmid
    omega
  let d := (b - a).toNat
  have hd : (d : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
  have hall := Finset.card_le_card hsub
  rw [hcard] at hall
  refine ⟨a, d, 3, by omega, by omega, ?_⟩
  intro x hx
  rw [← Finset.image_orderEmbOfFin_univ A hA] at hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨i.val, i.isLt, ?_⟩
  change e i = a + (i.val : ℤ) * (d : ℤ)
  fin_cases i
  · change a = a + 0 * (d : ℤ)
    simp
  · change b = a + 1 * (d : ℤ)
    omega
  · change c = a + 2 * (d : ℤ)
    omega

end Freiman3k4DoublingDag.CardThreeExactApFreimanEliminator
