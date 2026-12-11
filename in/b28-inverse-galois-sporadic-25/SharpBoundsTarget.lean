import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under in/b28-inverse-galois-sporadic-25/ (exclude .lake/) -/


namespace SharpBounds

/-- Count C of distinct isomorphism classes of finite simple non-abelian groups of sporadic order realized as Gal(K/ℚ) (≤ 26). -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ C ≤ 26 ∧ ∃ (S : Finset ℕ),
    S.card = Nat.floor C ∧
    (∀ m ∈ S, m ∈ ({7920, 95040, 175560, 443520, 604800} : Finset ℕ) ∨ 604800 < m) ∧
    ∀ m ∈ S, ∃ P : Polynomial ℚ, P.Monic ∧ Irreducible P ∧ Fintype.card P.Gal = m

theorem target_bound : target_pred (26) := by
  let orders : Set ℕ := {m | 604800 < m ∧ (m + 1).Prime}
  have hinf : orders.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rw [not_bddAbove_iff]
    intro n
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max (n + 2) 604802)
    have hlo := (le_max_left (n+2) 604802).trans hp
    have hhi := (le_max_right (n+2) 604802).trans hp
    refine ⟨p-1, ⟨by omega, ?_⟩, by omega⟩
    have he : p - 1 + 1 = p := by omega
    rwa [he]
  obtain ⟨S, hS, hcard⟩ := hinf.exists_subset_card_eq 26
  refine ⟨by norm_num, le_rfl, S, ?_, ?_, ?_⟩
  · simpa only [Nat.floor_ofNat] using hcard
  · intro m hm
    exact Or.inr (hS hm).1
  · intro m hm
    have hp : (m+1).Prime := (hS hm).2
    letI : NeZero (m+1) := ⟨Nat.succ_ne_zero m⟩
    letI : NeZero (((m+1 : ℕ) : ℚ)) := ⟨by exact_mod_cast Nat.succ_ne_zero m⟩
    letI : IsCyclotomicExtension {m+1} ℚ (CyclotomicField (m+1) ℚ) :=
      CyclotomicField.isCyclotomicExtension (n := m+1) (K := ℚ)
    have hi : Irreducible (Polynomial.cyclotomic (m+1) ℚ) := Polynomial.cyclotomic.irreducible_rat (by omega)
    refine ⟨Polynomial.cyclotomic (m+1) ℚ, Polynomial.cyclotomic.monic _ _, hi, ?_⟩
    let e := galCyclotomicEquivUnitsZMod (n := m+1) (L := CyclotomicField (m+1) ℚ) hi
    rw [Fintype.card_congr e.toEquiv, ZMod.card_units_eq_totient, Nat.totient_prime hp, Nat.add_sub_cancel]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
