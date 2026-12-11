import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_erdos_selfridge_covering_recip_floor/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Covering System Density Obstruction (Congruences Covering [0, M) Satisfy ∑ 1/m_i ≥ 1) (`lemma-erdos-selfridge-covering-recip-floor`): Fundamental density lower bound for covering systems: if k congruences x ≡ a_i (mod m_i) with m_i | M > 0 cover {0, ..., M - 1}, each class hits exactly M / m_i residues in [0, M), forcing ∑_{i=1}^k (1/m_i) >= 1 (which fails on sparse odd moduli without abundant LCM). -/
def lemma_erdos_selfridge_covering_recip_floor_spec : Prop :=
  ∀ (k M : ℕ) (a m : Fin k → ℕ),
    1 ≤ M →
    (∀ i : Fin k, 1 ≤ m i ∧ m i ∣ M) →
    (∀ x : ℕ, x < M → ∃ i : Fin k, x % m i = a i % m i) →
    M ≤ ∑ i : Fin k, (M / m i)

theorem target_lemma : lemma_erdos_selfridge_covering_recip_floor_spec := by
  intro k M a m _ hm hcover
  let F (i : Fin k) := (Finset.range M).filter (fun x => x%m i=a i%m i)
  have hF (i : Fin k) : (F i).card ≤ M/m i := by
    rw [← Finset.card_range (M/m i)]
    apply Finset.card_le_card_of_injOn (fun x : ℕ => x / m i)
    · intro x hx
      have hxM := Finset.mem_range.mp (Finset.mem_filter.mp (show x∈F i from hx)).1
      apply Finset.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (hm i).1).2
      rw [Nat.div_mul_cancel (hm i).2]
      exact hxM
    · intro x hx y hy he
      change x/m i = y/m i at he
      have hx' := (Finset.mem_filter.mp (show x∈F i from hx)).2
      have hy' := (Finset.mem_filter.mp (show y∈F i from hy)).2
      calc
        x = x%m i + m i*(x/m i) := (Nat.mod_add_div _ _).symm
        _ = y%m i + m i*(y/m i) := by rw [hx',hy',he]
        _ = y := Nat.mod_add_div _ _
  have hs : Finset.range M ⊆ Finset.univ.biUnion F := by
    intro x hx
    obtain ⟨i,hi⟩ := hcover x (Finset.mem_range.mp hx)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx,hi⟩⟩
  calc
    M = (Finset.range M).card := (Finset.card_range _).symm
    _ ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hs
    _ ≤ ∑ i, (F i).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hF i)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
