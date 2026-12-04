import TwinJacobsthal.CRTCounting

namespace TwinJacobsthal

/-- The invertible affine map on canonical residues. -/
def affineResidueMap (d r p : ℕ) (hp : 0 < p) (x : Fin p) : Fin p :=
  ⟨(d*x.val+r) % p, Nat.mod_lt _ hp⟩

theorem affineResidueMap_injective (d r p : ℕ) (hp : 0 < p) (hd : Nat.Coprime d p) :
    Function.Injective (affineResidueMap d r p hp) := by
  intro x y h
  have he : Nat.ModEq p (d*x.val+r) (d*y.val+r) := congrArg Fin.val h
  have hm : Nat.ModEq p (d*x.val) (d*y.val) :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl r) he
  have hxy := Nat.ModEq.cancel_left_of_coprime hd.symm hm
  exact Fin.ext (hxy.eq_of_lt_of_lt x.isLt y.isLt)

theorem affineResidueMap_bijective (d r p : ℕ) (hp : 0 < p) (hd : Nat.Coprime d p) :
    Function.Bijective (affineResidueMap d r p hp) :=
  (affineResidueMap_injective d r p hp hd).bijective_of_finite

/-- Pull back a finite set of canonical target residues along an affine map. -/
def affineResiduePreimage (d r p : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.range p).filter fun x => (d*x+r) % p ∈ A

theorem affineResiduePreimage_card (d r p : ℕ) (hp : 0 < p) (hd : Nat.Coprime d p)
    (A : Finset ℕ) (hA : ∀ a ∈ A, a < p) :
    (affineResiduePreimage d r p A).card = A.card := by
  apply Finset.card_bij (fun x _ => (d*x+r) % p)
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x hx y hy he
    have hmap : affineResidueMap d r p hp ⟨x, Finset.mem_range.mp (Finset.mem_filter.mp hx).1⟩ =
        affineResidueMap d r p hp ⟨y, Finset.mem_range.mp (Finset.mem_filter.mp hy).1⟩ := Fin.ext he
    exact congrArg Fin.val (affineResidueMap_injective d r p hp hd hmap)
  · intro a ha
    obtain ⟨x, hx⟩ := (affineResidueMap_bijective d r p hp hd).2 ⟨a, hA a ha⟩
    have he : (d*x.val+r) % p = a := congrArg Fin.val hx
    exact ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.isLt, he ▸ ha⟩, he⟩

theorem affineResiduePreimage_bounded {d r p a : ℕ} {A : Finset ℕ}
    (ha : a ∈ affineResiduePreimage d r p A) : a < p :=
  Finset.mem_range.mp (Finset.mem_filter.mp ha).1

/-- Arbitrary positions reduce to these canonical affine preimages. -/
theorem mod_mem_affineResiduePreimage {d r p : ℕ} (hp : 0 < p) (A : Finset ℕ) (x : ℕ) :
    x % p ∈ affineResiduePreimage d r p A ↔ (d*x+r) % p ∈ A := by
  simp only [affineResiduePreimage, Finset.mem_filter, Finset.mem_range,
    Nat.mod_lt x hp, true_and]
  simp [Nat.add_mod, Nat.mul_mod]

end TwinJacobsthal
