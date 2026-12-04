import Goldbach.AffineCRT

/-! A prime-power condition may be added to the CRT after erasing its base
prime from the other support. The new modulus has one prescribed residue. -/
open scoped BigOperators
namespace Goldbach
namespace ProductCRT

def conditionedResidues (N q k a m : ℕ) : Finset ℕ :=
  if m = q^k then {a % (q^k)} else goldbachResidues N m

theorem prime_power_not_mem_erase {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) : q^k ∉ S.erase q := by
  intro hm
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hm
  have hd : q ∣ q^k := dvd_pow_self q (by omega)
  have he : q = q^k := ((hS _ hmem).eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
  exact hne he.symm

theorem prime_power_support_pairwise {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {q k : ℕ} (hq : q.Prime) :
    Set.Pairwise ((insert (q^k) (S.erase q) : Finset ℕ) : Set ℕ) Nat.Coprime := by
  intro p hp r hr hpr
  simp only [Finset.mem_coe, Finset.mem_insert] at hp hr
  rcases hp with rfl | hp
  · rcases hr with rfl | hr
    · exact (hpr rfl).elim
    · exact ((Nat.coprime_primes hq (hS r (Finset.mem_erase.mp hr).2)).mpr
        (Ne.symm (Finset.mem_erase.mp hr).1)).pow_left k
  · rcases hr with rfl | hr
    · exact ((Nat.coprime_primes (hS p (Finset.mem_erase.mp hp).2) hq).mpr
        (Finset.mem_erase.mp hp).1).pow_right k
    · exact (Nat.coprime_primes (hS p (Finset.mem_erase.mp hp).2)
        (hS r (Finset.mem_erase.mp hr).2)).mpr hpr

theorem conditionedResidues_card_base (N q k a : ℕ) :
    (conditionedResidues N q k a (q^k)).card = 1 := by
  simp [conditionedResidues]

theorem conditionedResidues_card_other {N q k a p : ℕ} (hp : p ≠ q^k) :
    (conditionedResidues N q k a p).card = nu N p := by
  simp [conditionedResidues, hp, goldbachResidues_card]

theorem conditionedResidues_nonempty (N q k a m : ℕ) :
    (conditionedResidues N q k a m).Nonempty := by
  unfold conditionedResidues
  split_ifs
  · exact Finset.singleton_nonempty _
  · exact goldbachResidues_nonempty N m

theorem conditionedResidues_bounded {N q k a m : ℕ} (hm : 0 < m) :
    ∀ b ∈ conditionedResidues N q k a m, b < m := by
  intro b hb
  unfold conditionedResidues at hb
  split_ifs at hb with he
  · have hb' : b = a % (q^k) := Finset.mem_singleton.mp hb
    rw [hb', ← he]
    exact Nat.mod_lt a hm
  · exact goldbachResidues_bounded hm hb

theorem prime_power_conditioned_residue_discrepancy
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (N a d r L : ℕ)
    (hdq : d.Coprime q) (hdS : ∀ p ∈ S, d.Coprime p) :
    |(((Finset.range L).filter fun t =>
      (d*t+r) % (q^k) = a % (q^k) ∧
      ∀ p ∈ S.erase q, (d*t+r) % p ∈ goldbachResidues N p).card : ℚ) -
      ((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p)| <
      ∏ p ∈ S.erase q, (nu N p : ℚ) := by
  have hnot := prime_power_not_mem_erase hS hq hk
  have hpos : ∀ p ∈ insert (q^k) (S.erase q), 0 < p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact pow_pos hq.pos k
    · exact (hS p (Finset.mem_erase.mp hp).2).pos
  have h := affine_intersection_discrepancy (insert (q^k) (S.erase q))
    (conditionedResidues N q k a) hpos (prime_power_support_pairwise hS hq)
    (fun p hp => conditionedResidues_bounded (hpos p hp))
    (fun p _ => conditionedResidues_nonempty N q k a p) d r L (by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hdq.pow_right k
      · exact hdS p (Finset.mem_erase.mp hp).2)
  have he : (Finset.range L).filter (fun t => ∀ p ∈ insert (q^k) (S.erase q),
      (d*t+r) % p ∈ conditionedResidues N q k a p) =
      (Finset.range L).filter (fun t => (d*t+r) % (q^k) = a % (q^k) ∧
        ∀ p ∈ S.erase q, (d*t+r) % p ∈ goldbachResidues N p) := by
    apply Finset.filter_congr
    intro t _
    simp only [Finset.forall_mem_insert, conditionedResidues, if_pos rfl, ite_true,
      Finset.mem_singleton]
    apply and_congr Iff.rfl
    apply forall₂_congr
    intro p hp
    rw [if_neg (fun he : p = q^k => hnot (he ▸ hp))]
  have hcard : ∀ p ∈ S.erase q, (conditionedResidues N q k a p).card = nu N p :=
    fun p hp => conditionedResidues_card_other (fun he : p = q^k => hnot (he ▸ hp))
  rw [he, Finset.prod_insert hnot, Finset.prod_insert hnot, conditionedResidues_card_base] at h
  simp only [Nat.cast_one, one_mul] at h
  have hnum : (∏ p ∈ S.erase q, ((conditionedResidues N q k a p).card : ℚ)) =
      ∏ p ∈ S.erase q, (nu N p : ℚ) := Finset.prod_congr rfl (fun p hp => by rw [hcard p hp])
  have hden : (∏ p ∈ S.erase q, ((conditionedResidues N q k a p).card : ℚ)/p) =
      ∏ p ∈ S.erase q, (nu N p : ℚ)/p := Finset.prod_congr rfl (fun p hp => by rw [hcard p hp])
  rw [hnum, hden] at h
  simpa only [div_eq_mul_inv, one_mul, mul_assoc] using h

end ProductCRT
end Goldbach
