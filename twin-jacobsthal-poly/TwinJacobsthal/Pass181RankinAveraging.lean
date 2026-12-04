import TwinJacobsthal.Pass180RankinCofactors
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace TwinJacobsthal.Pass181

def twinLoss (p : ℕ) : ℕ := if p = 2 then 1 else 2

noncomputable def twinLocalDensity (p : ℕ) : ℝ := (p - twinLoss p : ℕ) / (p : ℝ)

noncomputable def twinLocalCandidates (T : Finset ℕ) (p r : ℕ) : Finset ℕ := by
  classical
  exact T.filter fun u => ¬ p ∣ r+u ∧ ¬ p ∣ r+u+2

theorem twin_local_allowed_card {p : ℕ} [NeZero p] (hp : p.Prime) (u : ℕ) :
    (Finset.univ.filter fun a : ZMod p => a+(u : ZMod p) ≠ 0 ∧ a+(u : ZMod p)+2 ≠ 0).card =
      p - twinLoss p := by
  classical
  let a := -(u : ZMod p)
  let b := -((u : ZMod p) + 2)
  have hset : (Finset.univ.filter fun r : ZMod p => r+(u : ZMod p) ≠ 0 ∧ r+(u : ZMod p)+2 ≠ 0) =
      Finset.univ \ ({a,b} : Finset (ZMod p)) := by
    ext r
    simp [a,b,add_assoc,add_eq_zero_iff_eq_neg]
  rw [hset, Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, ZMod.card]
  congr 1
  have hab : a = b ↔ p = 2 := by
    dsimp [a,b]
    rw [neg_inj, eq_comm, add_eq_left, ← Nat.cast_two, ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact Nat.prime_dvd_prime_iff_eq hp Nat.prime_two
  by_cases h : p = 2
  · simp [twinLoss, h, hab.mpr h]
  · simp [twinLoss, h, Finset.card_insert_of_not_mem, hab.not.mpr h]

theorem twin_local_average {p : ℕ} (hp : p.Prime) (T : Finset ℕ) :
    ∃ r : ℕ, ((twinLocalCandidates T p r).card : ℝ) ≤ (T.card : ℝ) * twinLocalDensity p := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  let T' : ZMod p → Finset ℕ := fun a =>
    T.filter fun u => a+(u : ZMod p) ≠ 0 ∧ a+(u : ZMod p)+2 ≠ 0
  have hsum : (∑ a : ZMod p, (T' a).card) = T.card * (p-twinLoss p) := by
    calc
      _ = ∑ a : ZMod p, ∑ u ∈ T, if a+(u : ZMod p) ≠ 0 ∧ a+(u : ZMod p)+2 ≠ 0 then 1 else 0 := by
        simp [T', Finset.sum_boole]
      _ = ∑ u ∈ T, ∑ a : ZMod p, if a+(u : ZMod p) ≠ 0 ∧ a+(u : ZMod p)+2 ≠ 0 then 1 else 0 :=
        Finset.sum_comm
      _ = _ := by simp [Finset.sum_boole, twin_local_allowed_card hp]
  have hsumR : ∑ a : ZMod p, ((T' a).card : ℝ) = (T.card : ℝ) * ((p-twinLoss p:ℕ):ℝ) := by
    exact_mod_cast hsum
  have hle : ∑ a : ZMod p, ((T' a).card : ℝ) ≤
      ∑ _ : ZMod p, (T.card : ℝ)*twinLocalDensity p := by
    rw [hsumR, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, twinLocalDensity]
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hle
  refine ⟨a.val, ?_⟩
  have he : twinLocalCandidates T p a.val = T' a := by
    ext u
    simp [twinLocalCandidates, T', ← ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.cast_add]
  rwa [he]

noncomputable def twinSiftByResidues (T S : Finset ℕ) (r : ℕ → ℕ) : Finset ℕ := by
  classical
  exact T.filter fun u => ∀ p ∈ S, ¬ p ∣ r p+u ∧ ¬ p ∣ r p+u+2

/-- Sequential averaging chooses residues at all primes and retains the
product of the local densities in the survivor bound. -/
theorem rankin_average_residues (T S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ r : ℕ → ℕ, ((twinSiftByResidues T S r).card : ℝ) ≤
      (T.card : ℝ) * ∏ p ∈ S, twinLocalDensity p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    simp [twinSiftByResidues]
  | @insert p S hp ih =>
    obtain ⟨r, hr⟩ := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    obtain ⟨a, ha⟩ := twin_local_average (hS p (Finset.mem_insert_self ..))
      (twinSiftByResidues T S r)
    let s := Function.update r p a
    refine ⟨s, ?_⟩
    have he : twinSiftByResidues T (insert p S) s =
        twinLocalCandidates (twinSiftByResidues T S r) p a := by
      ext u
      simp only [twinSiftByResidues, twinLocalCandidates, Finset.mem_filter, Finset.forall_mem_insert]
      have ht : ∀ q ∈ S, s q = r q := fun q hq => Function.update_of_ne (ne_of_mem_of_not_mem hq hp) ..
      simp only [show s p = a by simp [s]]
      constructor
      · rintro ⟨hu,hp',hS'⟩
        exact ⟨⟨hu, fun q hq => by simpa only [ht q hq] using hS' q hq⟩,hp'⟩
      · rintro ⟨⟨hu,hS'⟩,hp'⟩
        exact ⟨hu,hp',fun q hq => by simpa only [ht q hq] using hS' q hq⟩
    rw [he, Finset.prod_insert hp]
    have hnonneg : 0 ≤ twinLocalDensity p := by unfold twinLocalDensity; positivity
    exact ha.trans ((mul_le_mul_of_nonneg_right hr hnonneg).trans_eq (by ring))

/-- Realize the selected small-prime residues by one shift while fixing the
shift to zero on the middle primes. -/
theorem rankin_average_crt (T S M : Finset ℕ)
    (hP : ∀ p ∈ S ∪ M, p.Prime) (hdisj : Disjoint S M)
    (hT : ∀ u ∈ T, ∀ p ∈ M, ¬ p ∣ u ∧ ¬ p ∣ u+2) :
    ∃ k : ℕ, (∀ p ∈ M, p ∣ k) ∧
      ((twinSiftByResidues T (S ∪ M) (fun _ => k)).card : ℝ) ≤
        (T.card : ℝ) * ∏ p ∈ S, twinLocalDensity p := by
  classical
  obtain ⟨r, hr⟩ := rankin_average_residues T S (fun p hp => hP p (Finset.mem_union_left _ hp))
  let a : ℕ → ℕ := fun p => if p ∈ S then r p else 0
  let k := Nat.chineseRemainderOfFinset a id (S ∪ M) (fun p hp => (hP p hp).ne_zero)
    (fun p hp q hq hne => (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hne)
  have hk (p : ℕ) (hp : p ∈ S ∪ M) : (k : ℕ) ≡ a p [MOD p] := k.property p hp
  have hS (p : ℕ) (hp : p ∈ S) : (k : ℕ) ≡ r p [MOD p] := by
    simpa [a,hp] using hk p (Finset.mem_union_left _ hp)
  have hM (p : ℕ) (hp : p ∈ M) : p ∣ (k : ℕ) := by
    have hpS : p ∉ S := fun hs => Finset.disjoint_left.mp hdisj hs hp
    exact Nat.modEq_zero_iff_dvd.mp (by simpa [a,hpS] using hk p (Finset.mem_union_right _ hp))
  have hpShift {p u v : ℕ} (h : (k : ℕ) ≡ v [MOD p]) :
      (p ∣ (k : ℕ)+u) ↔ p ∣ v+u := by
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h' => (h.add_right u).symm.trans h', fun h' => (h.add_right u).trans h'⟩
  have he : twinSiftByResidues T (S ∪ M) (fun _ => k) = twinSiftByResidues T S r := by
    ext u
    simp only [twinSiftByResidues, Finset.mem_filter]
    constructor
    · rintro ⟨hu,h⟩
      exact ⟨hu, fun p hp => by
        simpa only [Nat.add_assoc, hpShift (hS p hp)] using h p (Finset.mem_union_left _ hp)⟩
    · rintro ⟨hu,h⟩
      refine ⟨hu, fun p hp => ?_⟩
      rcases Finset.mem_union.mp hp with hp | hp
      · simpa only [Nat.add_assoc, hpShift (hS p hp)] using h p hp
      · have hmod := Nat.modEq_zero_iff_dvd.mpr (hM p hp)
        simpa only [Nat.add_assoc, hpShift hmod, zero_add] using hT u hu p hp
  exact ⟨k,hM,he ▸ hr⟩

end TwinJacobsthal.Pass181
