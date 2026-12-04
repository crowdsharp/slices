import Goldbach.LocalSieve
import TwinJacobsthal.AffineResidueCounting

/-! Reuse the companion's exact CRT and residue-counting proofs for Goldbach.
The imported companion files are unchanged from TwinJacobsthal Pass69.
All local cardinalities and affine invertibility assumptions are explicit. -/
namespace Goldbach
namespace ProductCRT
open scoped BigOperators
open TwinJacobsthal

theorem affine_intersection_discrepancy (S : Finset ℕ) (A : ℕ → Finset ℕ)
    (hpos : ∀ p ∈ S, 0 < p) (hcop : Set.Pairwise (S : Set ℕ) Nat.Coprime)
    (hcanonical : ∀ p ∈ S, ∀ a ∈ A p, a < p)
    (hne : ∀ p ∈ S, (A p).Nonempty) (d r L : ℕ)
    (hd : ∀ p ∈ S, d.Coprime p) :
    |(((Finset.range L).filter fun t => ∀ p ∈ S, (d*t+r) % p ∈ A p).card : ℚ) -
      (L : ℚ) * ∏ p ∈ S, ((A p).card : ℚ) / p| < ∏ p ∈ S, ((A p).card : ℚ) := by
  let B := fun p => affineResiduePreimage d r p (A p)
  have hc : ∀ p ∈ S, (B p).card = (A p).card := fun p hp =>
    affineResiduePreimage_card d r p (hpos p hp) (hd p hp) (A p) (hcanonical p hp)
  have hb : ∀ p ∈ S, (B p).Nonempty := by
    intro p hp
    apply Finset.card_pos.mp
    rw [hc p hp]
    exact Finset.card_pos.mpr (hne p hp)
  have he : (Finset.range L).filter (fun t => ∀ p ∈ S, (d*t+r) % p ∈ A p) =
      (Finset.range L).filter (fun t => ∀ p ∈ S, t % p ∈ B p) := by
    apply Finset.filter_congr
    intro t _
    apply forall₂_congr
    intro p hp
    exact (mod_mem_affineResiduePreimage (hpos p hp) (A p) t).symm
  rw [he]
  have h := crt_intersection_discrepancy S B hpos hcop
    (fun _ _ _ ha => affineResiduePreimage_bounded ha) hb L
  have hn : (∏ p ∈ S, ((B p).card : ℚ)) = ∏ p ∈ S, ((A p).card : ℚ) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [hc p hp]
  have hf : (∏ p ∈ S, ((B p).card : ℚ) / p) = ∏ p ∈ S, ((A p).card : ℚ) / p := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [hc p hp]
  simpa only [hn,hf] using h

def goldbachResidues (N p : ℕ) : Finset ℕ := {0, N % p}

theorem goldbachResidues_bounded {N p : ℕ} (hp : 0 < p) {a : ℕ}
    (ha : a ∈ goldbachResidues N p) : a < p := by
  simp only [goldbachResidues,Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact hp
  · exact Nat.mod_lt _ hp

theorem goldbachResidues_nonempty (N p : ℕ) : (goldbachResidues N p).Nonempty := by
  exact ⟨0,Finset.mem_insert_self _ _⟩

theorem goldbachResidues_card (N p : ℕ) : (goldbachResidues N p).card = nu N p := by
  by_cases h : p ∣ N
  · simp [goldbachResidues,nu,h,Nat.mod_eq_zero_of_dvd h]
  · have hm : N % p ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using h
    simp [goldbachResidues,nu,h,hm,Ne.symm hm]

theorem prime_set_pairwise (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) :
    Set.Pairwise (S : Set ℕ) Nat.Coprime := by
  intro p hpS q hqS hpq
  exact (hp p hpS).coprime_iff_not_dvd.mpr (fun h => hpq ((hp q hqS).eq_one_or_self_of_dvd p h |>.resolve_left (hp p hpS).ne_one))

theorem goldbach_affine_discrepancy (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (N d r L : ℕ) (hd : ∀ p ∈ S, d.Coprime p) :
    |(((Finset.range L).filter fun t => ∀ p ∈ S,
      (d*t+r) % p ∈ goldbachResidues N p).card : ℚ) -
      (L : ℚ) * ∏ p ∈ S, (nu N p : ℚ) / p| < ∏ p ∈ S, (nu N p : ℚ) := by
  have h := affine_intersection_discrepancy S (goldbachResidues N)
    (fun p hpS => (hp p hpS).pos) (prime_set_pairwise S hp)
    (fun p hpS _ ha => goldbachResidues_bounded (hp p hpS).pos ha)
    (fun p _ => goldbachResidues_nonempty N p) d r L hd
  simpa only [goldbachResidues_card] using h

theorem goldbach_remainder_le_two_pow (S : Finset ℕ) (N : ℕ) :
    (∏ p ∈ S, (nu N p : ℚ)) ≤ (2 : ℚ)^S.card := by
  calc
    _ ≤ ∏ _p ∈ S, (2 : ℚ) := Finset.prod_le_prod
      (fun _ _ => Nat.cast_nonneg _) (fun p _ => by exact_mod_cast (nu_bounds N p).2)
    _ = _ := by simp

theorem mod_mem_goldbachResidues_iff {p N x : ℕ} (hp : p.Prime) (hx : x ≤ N) :
    x % p ∈ goldbachResidues N p ↔ p ∣ x*(N-x) := by
  simp only [goldbachResidues,Finset.mem_insert,Finset.mem_singleton,hp.dvd_mul]
  exact or_congr Nat.dvd_iff_mod_eq_zero.symm (Nat.modEq_iff_dvd' hx)

def affineProductCount (S : Finset ℕ) (N d r L : ℕ) : ℕ :=
  ((Finset.range L).filter fun t => ∀ p ∈ S, p ∣ (d*t+r)*(N-(d*t+r))).card

theorem affineProductCount_discrepancy (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (N d r L : ℕ) (hd : ∀ p ∈ S, d.Coprime p)
    (hwindow : ∀ t < L, d*t+r ≤ N) :
    |(affineProductCount S N d r L : ℚ) -
      (L : ℚ) * ∏ p ∈ S, (nu N p : ℚ) / p| < ∏ p ∈ S, (nu N p : ℚ) := by
  have he : (Finset.range L).filter (fun t => ∀ p ∈ S, p ∣ (d*t+r)*(N-(d*t+r))) =
      (Finset.range L).filter (fun t => ∀ p ∈ S, (d*t+r) % p ∈ goldbachResidues N p) := by
    apply Finset.filter_congr
    intro t ht
    apply forall₂_congr
    intro p hpS
    exact (mod_mem_goldbachResidues_iff (hp p hpS) (hwindow t (Finset.mem_range.mp ht))).symm
  rw [affineProductCount,he]
  exact goldbach_affine_discrepancy S hp N d r L hd

theorem affineProductCount_error_lt_two_pow (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (N d r L : ℕ) (hd : ∀ p ∈ S, d.Coprime p)
    (hwindow : ∀ t < L, d*t+r ≤ N) :
    |(affineProductCount S N d r L : ℚ) -
      (L : ℚ) * ∏ p ∈ S, (nu N p : ℚ) / p| < (2 : ℚ)^S.card :=
  (affineProductCount_discrepancy S hp N d r L hd hwindow).trans_le
    (goldbach_remainder_le_two_pow S N)

theorem six_coprime_prime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : Nat.Coprime 6 p := by
  apply Nat.Coprime.symm
  apply (hp.coprime_iff_not_dvd).mpr
  intro h
  have : p ∣ 2*3 := h
  rcases hp.dvd_mul.mp this with h2 | h3
  · have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega

theorem six_wheel_product_discrepancy (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (h5 : ∀ p ∈ S, 5 ≤ p) (N r L : ℕ)
    (hwindow : ∀ t < L, 6*t+r ≤ N) :
    |(affineProductCount S N 6 r L : ℚ) -
      (L : ℚ) * ∏ p ∈ S, (nu N p : ℚ) / p| < ∏ p ∈ S, (nu N p : ℚ) :=
  affineProductCount_discrepancy S hp N 6 r L
    (fun p hpS => six_coprime_prime (hp p hpS) (h5 p hpS)) hwindow

theorem scaled_product_dvd_iff {p c x N : ℕ} (hp : p.Prime) (hc : c.Coprime p) :
    p ∣ (c*x)*(N-c*x) ↔ p ∣ x*(N-c*x) := by
  rw [mul_assoc,hp.dvd_mul]
  exact or_iff_right ((hp.coprime_iff_not_dvd).mp hc.symm)

theorem scaled_affine_product_discrepancy (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (N c d r L : ℕ) (hc : ∀ p ∈ S, c.Coprime p) (hd : ∀ p ∈ S, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    |(((Finset.range L).filter fun t => ∀ p ∈ S,
        p ∣ (d*t+r)*(N-c*(d*t+r))).card : ℚ) -
      (L : ℚ) * ∏ p ∈ S, (nu N p : ℚ) / p| < ∏ p ∈ S, (nu N p : ℚ) := by
  have ha (t : ℕ) : (c*d)*t+c*r = c*(d*t+r) := by ring
  have he : affineProductCount S N (c*d) (c*r) L =
      ((Finset.range L).filter fun t => ∀ p ∈ S, p ∣ (d*t+r)*(N-c*(d*t+r))).card := by
    unfold affineProductCount
    congr 1
    apply Finset.filter_congr
    intro t _
    apply forall₂_congr
    intro p hpS
    rw [ha]
    exact scaled_product_dvd_iff (hp p hpS) (hc p hpS)
  have h := affineProductCount_discrepancy S hp N (c*d) (c*r) L
    (fun p hpS => Nat.coprime_mul_iff_left.mpr ⟨hc p hpS,hd p hpS⟩)
    (fun t ht => by simpa only [ha] using hwindow t ht)
  simpa only [he] using h

theorem odd_wheel_product_discrepancy (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (h5 : ∀ p ∈ S, 5 ≤ p) (N r L : ℕ)
    (hwindow : ∀ t < L, 2*(6*t+r) ≤ N) :
    |(((Finset.range L).filter fun t => ∀ p ∈ S,
        p ∣ (6*t+r)*(N-2*(6*t+r))).card : ℚ) -
      (L : ℚ) * ∏ p ∈ S, (nu N p : ℚ) / p| < ∏ p ∈ S, (nu N p : ℚ) := by
  apply scaled_affine_product_discrepancy S hp N 2 6 r L _
    (fun p hpS => six_coprime_prime (hp p hpS) (h5 p hpS)) hwindow
  intro p hpS
  apply Nat.Coprime.symm
  apply (hp p hpS).coprime_iff_not_dvd.mpr
  intro h
  have := Nat.le_of_dvd (by decide : 0 < 2) h
  have := h5 p hpS
  omega

end ProductCRT
end Goldbach
