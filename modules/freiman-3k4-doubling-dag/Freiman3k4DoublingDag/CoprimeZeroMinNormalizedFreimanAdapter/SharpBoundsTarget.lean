import Freiman3k4DoublingDag.Specs
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace Freiman3k4DoublingDag.CoprimeZeroMinNormalizedFreimanAdapter


theorem coprime_norm_freiman_ok : Freiman3k4DoublingDag.Specs.CoprimeZeroMinNormalizedFreimanAdapterSpec := by
  classical
  intro normalized A hA sumA hsum
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let a := A.min' hne
  let diff (x : ℤ) := (x - a).toNat
  let d : ℕ := A.gcd diff
  let norm (x : ℤ) := diff x / d
  let B := A.image norm
  let sumB := (B.product B).image (fun p => p.1 + p.2)
  have ha : a ∈ A := Finset.min'_mem A hne
  have hcast (x : ℤ) (hx : x ∈ A) : (diff x : ℤ) = x - a :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.min'_le A x hx))
  have hdvd (x : ℤ) (hx : x ∈ A) : d ∣ diff x := Finset.gcd_dvd hx
  have hd : 0 < d := by
    by_contra! h
    have hz : d = 0 := by omega
    have hsub : A ⊆ {a} := by
      intro x hx
      have hdx := hdvd x hx
      rw [hz, zero_dvd_iff] at hdx
      have hc := hcast x hx
      rw [hdx] at hc
      exact Finset.mem_singleton.mpr (by omega)
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  have hrec (x : ℤ) (hx : x ∈ A) : x = a + (norm x : ℤ) * (d : ℤ) := by
    have hm : ((norm x * d : ℕ) : ℤ) = (diff x : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel (hdvd x hx))
    push_cast at hm
    rw [hm, hcast x hx]
    ring
  have hBcard : B.card = A.card := Finset.card_image_of_injOn (by
    intro x hx y hy he
    rw [hrec x hx, hrec y hy, he])
  have hBzero : 0 ∈ B := Finset.mem_image.mpr ⟨a, ha, by simp [norm, diff]⟩
  have hprimitive (g : ℕ) (hg : ∀ b ∈ B, g ∣ b) : g = 1 := by
    have hh : g * d ∣ d := Finset.dvd_gcd (by
      intro x hx
      obtain ⟨t, ht⟩ := hg (norm x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      refine ⟨t, ?_⟩
      calc
        diff x = norm x * d := (Nat.div_mul_cancel (hdvd x hx)).symm
        _ = g * d * t := by rw [ht]; ac_rfl)
    have h1 : g * d ∣ 1 * d := by simpa only [one_mul] using hh
    exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_right hd h1)
  let lift (j : ℕ) : ℤ := a + a + (j : ℤ) * (d : ℤ)
  have hlift : Function.Injective lift := by
    intro j k h
    have hmul : (j : ℤ) * (d : ℤ) = (k : ℤ) * (d : ℤ) := add_left_cancel h
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    exact_mod_cast (mul_right_cancel₀ hd' hmul)
  have hsumEq : sumB.image lift = sumA := by
    ext z
    constructor
    · intro hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨⟨x', y'⟩, hxy, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp (Finset.mem_product.mp hxy).1
      obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp (Finset.mem_product.mp hxy).2
      refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
      change x + y = lift (x' + y')
      change norm x = x' at hx'
      change norm y = y' at hy'
      rw [← hx', ← hy']
      dsimp [lift]
      push_cast
      linarith only [hrec x hx, hrec y hy]
    · intro hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      refine Finset.mem_image.mpr ⟨norm x + norm y, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨(norm x, norm y), Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩, rfl⟩
      · change lift (norm x + norm y) = x + y
        dsimp [lift]
        push_cast
        linarith only [hrec x hx, hrec y hy]
  have hsumCard : sumB.card = sumA.card := by
    rw [← hsumEq, Finset.card_image_of_injective _ hlift]
  have hbound := normalized B (by rwa [hBcard]) hBzero hprimitive (by
    change sumB.card ≤ 3 * B.card - 4
    rwa [hsumCard, hBcard])
  refine ⟨a, d, sumA.card - A.card + 1, hd, le_rfl, ?_⟩
  intro x hx
  have hmem : norm x ∈ B := Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have h := hbound (norm x) hmem
  change norm x ≤ sumB.card - B.card at h
  rw [hsumCard, hBcard] at h
  exact ⟨norm x, Nat.lt_succ_of_le h, hrec x hx⟩

end Freiman3k4DoublingDag.CoprimeZeroMinNormalizedFreimanAdapter
