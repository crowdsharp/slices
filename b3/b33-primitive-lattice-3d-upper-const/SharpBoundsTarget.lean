import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b33-primitive-lattice-3d-upper-const/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- 3D Primitive Lattice Box Count #{1 ≤ x,y,z ≤ B : gcd(x,y,z) = 1} ≤ C · B³ (`#{1 <= x, y, z <= B : gcd(x, gcd(y, z)) = 1} <= C * B^3  (all B >= 2)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (B : ℕ), 2 ≤ B → (((Finset.Icc 1 B ×ˢ (Finset.Icc 1 B ×ˢ Finset.Icc 1 B)).filter (fun t => Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1)).card : ℝ) ≤ C * (B : ℝ) ^ 3

private theorem count_primitive_bound (B : ℕ) (hB : 6≤B) :
    ((((Finset.Icc 1 B ×ˢ (Finset.Icc 1 B ×ˢ Finset.Icc 1 B)).filter
      (fun t => Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1)).card : ℝ)) ≤
      (25/27:ℝ)*(B:ℝ)^3 := by
  let S := Finset.Icc 1 B
  let X := S ×ˢ (S ×ˢ S)
  let Good := X.filter (fun t => Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1)
  let E := (Finset.Icc 1 (B/2)).image (fun i => 2*i)
  let Bad := E ×ˢ (E ×ˢ E)
  have hE : E ⊆ S := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hBad : Bad ⊆ X := by
    intro t ht
    obtain ⟨h1,h23⟩ := Finset.mem_product.mp ht
    obtain ⟨h2,h3⟩ := Finset.mem_product.mp h23
    exact Finset.mem_product.mpr ⟨hE h1,Finset.mem_product.mpr ⟨hE h2,hE h3⟩⟩
  have hdiv (a : ℕ) (ha : a∈E) : 2∣a := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact dvd_mul_right _ _
  have hdis : Disjoint Good Bad := by
    apply Finset.disjoint_left.mpr
    intro t hg hb
    have hgcd := (Finset.mem_filter.mp hg).2
    obtain ⟨h1,h23⟩ := Finset.mem_product.mp hb
    obtain ⟨h2,h3⟩ := Finset.mem_product.mp h23
    have hbad := Nat.dvd_gcd (hdiv _ h1) (Nat.dvd_gcd (hdiv _ h2) (hdiv _ h3))
    rw [hgcd] at hbad
    exact (by decide : ¬ (2:ℕ)∣1) hbad
  have hGood : Good ⊆ X := fun _ h => (Finset.mem_filter.mp h).1
  have hsum := Finset.card_le_card (Finset.union_subset hGood hBad)
  change (Good ∪ Bad).card ≤ X.card at hsum
  rw [Finset.card_union_of_disjoint hdis] at hsum
  have hES : E.card=B/2 := by
    unfold E
    rw [Finset.card_image_of_injective _ (by intro a b h; change 2*a=2*b at h; omega),Nat.card_Icc]
    omega
  have hSS : S.card=B := by change (Finset.Icc 1 B).card=B; rw [Nat.card_Icc]; omega
  change Good.card+Bad.card≤X.card at hsum
  have hBcard : Bad.card=(B/2)^3 := by
    simp only [Bad,Finset.card_product,hES]
    ring
  have hXcard : X.card=B^3 := by
    simp only [X,Finset.card_product,hSS]
    ring
  rw [hBcard,hXcard] at hsum
  have hreal : (Good.card:ℝ)+((B/2:ℕ):ℝ)^3 ≤ (B:ℝ)^3 := by exact_mod_cast hsum
  have hrat : (3/7:ℝ)*(B:ℝ) ≤ ((B/2:ℕ):ℝ) := by
    have h : (3:ℝ)*(B:ℝ) ≤ 7*((B/2:ℕ):ℝ) := by exact_mod_cast (show 3*B≤7*(B/2) by omega)
    linarith only [h]
  have hp := pow_le_pow_left₀ (by positivity) hrat 3
  rw [mul_pow] at hp
  have hfrac : (2/27:ℝ)*(B:ℝ)^3 ≤ (3/7:ℝ)^3*(B:ℝ)^3 :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  change (Good.card:ℝ) ≤ _
  linarith only [hreal,hp,hfrac]

theorem target_bound : target_pred (25/27) := by
  intro B hB
  by_cases h : 6≤B
  · exact count_primitive_bound B h
  · let C := ((Finset.Icc 1 B ×ˢ (Finset.Icc 1 B ×ˢ Finset.Icc 1 B)).filter
      (fun t => Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2)=1)).card
    have hc : 27*C≤25*B^3 := by
      dsimp [C]
      interval_cases B <;> decide +kernel
    have hr : (27:ℝ)*C≤25*(B:ℝ)^3 := by exact_mod_cast hc
    change (C:ℝ) ≤ _
    linarith only [hr]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
