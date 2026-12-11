import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_pick_right_triangle_diagonal_split/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Pick's Theorem on Axis-Aligned Right Triangles {(x, y) ∈ ℕ² : b x + a y ≤ a b} (ab = 2 I + (a + b + gcd(a, b)) − 2) (`lemma-pick-right-triangle-diagonal-split`): Reflection (x, y) ↦ (a − x, b − y) pairs the (a − 1)(b − 1) − (gcd(a, b) − 1) off-diagonal interior rectangle lattice points equally between the two congruent right triangles, proving 2I = (a−1)(b−1) − gcd(a,b) + 1 = ab − a − b − gcd(a,b) + 2! -/
def lemma_pick_right_triangle_diagonal_split_spec : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
    let box := (Finset.Ico 1 a).product (Finset.Ico 1 b)
    let I := (box.filter (fun p : ℕ × ℕ => b * p.1 + a * p.2 < a * b)).card
    2 * I + (a + b + Nat.gcd a b) - 2 = a * b

private theorem diagonal_box_card (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((Finset.Ico 1 a).product (Finset.Ico 1 b)).filter
      (fun p : ℕ × ℕ => b * p.1 + a * p.2 = a * b)).card = a.gcd b - 1 := by
  let d := a.gcd b
  let A := a / d
  let B := b / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have hA : 0 < A := Nat.div_gcd_pos_of_pos_left b ha
  have hB : 0 < B := Nat.div_gcd_pos_of_pos_right a hb
  have a_eq : A * d = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have b_eq : B * d = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hcop : A.Coprime B := Nat.coprime_div_gcd_div_gcd hd
  let f (i : ℕ) : ℕ × ℕ := (A * i, B * (d - i))
  have hzero (x y : ℕ) : b * x + a * y = a * b ↔ B * x + A * y = A * B * d := by
    have h₁ : (B * x + A * y) * d = b * x + a * y := by rw [← a_eq, ← b_eq]; ring
    have h₂ : (A * B * d) * d = a * b := by rw [← a_eq, ← b_eq]; ring
    constructor
    · intro h
      exact Nat.mul_right_cancel hd (h₁.trans (h.trans h₂.symm))
    · intro h
      rw [← h₁, h, h₂]
  have himage : (Finset.Ico 1 d).image f = ((Finset.Ico 1 a).product (Finset.Ico 1 b)).filter
      (fun p : ℕ × ℕ => b * p.1 + a * p.2 = a * b) := by
    apply Finset.ext
    rintro ⟨x, y⟩
    constructor
    · intro h
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      have hdt : 0 < d - i := by omega
      have hdi : d - i < d := by omega
      have hx : A * i ∈ Finset.Ico 1 a := Finset.mem_Ico.mpr
        ⟨Nat.mul_pos hA hi₁, (Nat.mul_lt_mul_of_pos_left hi₂ hA).trans_eq a_eq⟩
      have hy : B * (d - i) ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr
        ⟨Nat.mul_pos hB hdt, (Nat.mul_lt_mul_of_pos_left hdi hB).trans_eq b_eq⟩
      have he : B * (A * i) + A * (B * (d - i)) = A * B * d := by
        calc
          _ = A * B * (d - i + i) := by ring
          _ = _ := by rw [Nat.sub_add_cancel hi₂.le]
      have hmem : f i ∈ ((Finset.Ico 1 a).product (Finset.Ico 1 b)).filter
          (fun p : ℕ × ℕ => b * p.1 + a * p.2 = a * b) :=
        Finset.mem_filter.mpr ⟨Finset.mk_mem_product hx hy, (hzero _ _).mpr he⟩
      exact heq ▸ hmem
    · intro h
      obtain ⟨hmem, he⟩ := Finset.mem_filter.mp h
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
      have he' : B * x + A * y = A * B * d := (hzero _ _).mp he
      have hdiv : A ∣ B * x := by
        apply (Nat.dvd_add_iff_left (dvd_mul_right A y)).mpr
        rw [he', Nat.mul_assoc]
        exact dvd_mul_right _ _
      obtain ⟨i, hi⟩ := hcop.dvd_of_dvd_mul_left hdiv
      change 1 ≤ x at hx₁
      change x < a at hx₂
      have hi₁ : 1 ≤ i := by
        by_contra! hh
        have hz : i = 0 := by omega
        rw [hi, hz, mul_zero] at hx₁
        omega
      have hi₂ : i < d := by
        by_contra! hh
        have hle := Nat.mul_le_mul_left A hh
        rw [a_eq, ← hi] at hle
        exact hx₂.not_ge hle
      have hy' : y = B * (d - i) := by
        apply Nat.mul_left_cancel hA
        have hval : A * y = A * B * d - B * x := by omega
        rw [hval, hi, show B * (A * i) = A * B * i by ring, ← Nat.mul_sub_left_distrib]
        ring
      exact Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨hi₁, hi₂⟩, Prod.ext hi.symm hy'.symm⟩
  have hinj : Function.Injective f := fun i j he => Nat.mul_left_cancel hA (congrArg Prod.fst he)
  rw [← himage, Finset.card_image_of_injective _ hinj, Nat.card_Ico]

private theorem box_split (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let box := (Finset.Ico 1 a).product (Finset.Ico 1 b)
    2 * (box.filter fun p : ℕ × ℕ => b * p.1 + a * p.2 < a * b).card + (a.gcd b - 1) = box.card := by
  intro box
  let w (p : ℕ × ℕ) := b * p.1 + a * p.2
  let low := box.filter (fun p => w p < a * b)
  let high := box.filter (fun p => a * b < w p)
  let mid := box.filter (fun p => w p = a * b)
  let reflect (p : ℕ × ℕ) := (a - p.1, b - p.2)
  have hreflect (p : ℕ × ℕ) (hp : p ∈ box) :
      reflect p ∈ box ∧ reflect (reflect p) = p ∧ w p + w (reflect p) = 2 * (a * b) := by
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
    obtain ⟨hy₁, hy₂⟩ := Finset.mem_Ico.mp hy
    have hxa : a - p.1 ∈ Finset.Ico 1 a := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hyb : b - p.2 ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    refine ⟨Finset.mk_mem_product hxa hyb, ?_, ?_⟩
    · apply Prod.ext
      · change a - (a - p.1) = p.1
        omega
      · change b - (b - p.2) = p.2
        omega
    · have h₁ := Nat.mul_le_mul_left b hx₂.le
      have h₂ := Nat.mul_le_mul_left a hy₂.le
      dsimp only [w, reflect]
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_comm b a] at *
      omega
  have hpair : low.card = high.card := by
    refine Finset.card_nbij' reflect reflect ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hr, _, hw⟩ := hreflect p hmem
      exact Finset.mem_filter.mpr ⟨hr, by omega⟩
    · intro p hp
      obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hr, _, hw⟩ := hreflect p hmem
      exact Finset.mem_filter.mpr ⟨hr, by omega⟩
    · intro p hp
      exact (hreflect p (Finset.mem_filter.mp hp).1).2.1
    · intro p hp
      exact (hreflect p (Finset.mem_filter.mp hp).1).2.1
  let rest := box.filter (fun p => ¬ w p < a * b)
  have he₁ : low.card + rest.card = box.card := Finset.card_filter_add_card_filter_not _
  have he₂ : (rest.filter (fun p => w p = a * b)).card +
      (rest.filter (fun p => ¬ w p = a * b)).card = rest.card := Finset.card_filter_add_card_filter_not _
  have hm : rest.filter (fun p => w p = a * b) = mid := by
    ext p
    simp only [rest, mid, Finset.mem_filter]
    exact ⟨fun ⟨⟨h, _⟩, he⟩ => ⟨h, he⟩, fun ⟨h, he⟩ => ⟨⟨h, by omega⟩, he⟩⟩
  have hh : rest.filter (fun p => ¬ w p = a * b) = high := by
    ext p
    simp only [rest, high, Finset.mem_filter]
    exact ⟨fun ⟨⟨h, hl⟩, he⟩ => ⟨h, by omega⟩, fun ⟨h, hl⟩ => ⟨⟨h, by omega⟩, by omega⟩⟩
  rw [hm, hh, ← hpair] at he₂
  have hmid : mid.card = a.gcd b - 1 := diagonal_box_card a b ha hb
  change 2 * low.card + (a.gcd b - 1) = box.card
  omega

theorem target_lemma : lemma_pick_right_triangle_diagonal_split_spec := by
  intro a b ha hb box I
  have h := box_split a b ha hb
  change 2 * I + (a.gcd b - 1) = box.card at h
  have hc : box.card = (a - 1) * (b - 1) := by
    exact (Finset.card_product _ _).trans (congrArg₂ (· * ·) (Nat.card_Ico _ _) (Nat.card_Ico _ _))
  rw [hc] at h
  have hd : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have he : (a - 1) * (b - 1) + a + b = a * b + 1 := by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
