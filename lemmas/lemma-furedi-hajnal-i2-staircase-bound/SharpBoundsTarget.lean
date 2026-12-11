import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_furedi_hajnal_i2_staircase_bound/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Exact k = 2 Füredi–Hajnal Staircase Bound (Avoiding I₂ = [[1,0],[0,1]] ⟹ ≤ 2n − 1 Ones) (`lemma-furedi-hajnal-i2-staircase-bound`): Proves that any n × n (n ≥ 1) binary matrix avoiding the 2 × 2 identity pattern [[1,0],[0,1]] maps injectively under (r, c) ↦ r + (n − 1 − c) ∈ {0, …, 2n − 2}: two distinct entries with equal image satisfy r₂ − r₁ = c₂ − c₁ ≠ 0, placing one strictly southeast of the other and proving |ones(A)| ≤ 2n − 1. -/
def lemma_furedi_hajnal_i2_staircase_bound_spec : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (A : Fin n → Fin n → Bool),
      (¬ ∃ r1 r2 c1 c2 : Fin n, r1 < r2 ∧ c1 < c2 ∧ A r1 c1 = true ∧ A r2 c2 = true) →
      (Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = true)).card ≤ 2 * n - 1

private theorem staircase_card {n : ℕ} (A : Fin n → Fin n → Bool)
    (hA : ¬ ∃ r₁ r₂ c₁ c₂ : Fin n, r₁ < r₂ ∧ c₁ < c₂ ∧ A r₁ c₁ = true ∧ A r₂ c₂ = true) :
    (Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = true)).card ≤ 2 * n - 1 := by
  classical
  let index (p : Fin n × Fin n) : Fin (2 * n - 1) :=
    ⟨p.1.val + (n - 1 - p.2.val), by have := p.1.isLt; have := p.2.isLt; omega⟩
  have hcard : (Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = true)).card ≤
      (Finset.univ : Finset (Fin (2 * n - 1))).card := by
    refine Finset.card_le_card_of_injOn index (fun _ _ => Finset.mem_univ _) ?_
    rintro ⟨r, c⟩ hp ⟨s, d⟩ hq he
    have hp' : A r c = true := (Finset.mem_filter.mp hp).2
    have hq' : A s d = true := (Finset.mem_filter.mp hq).2
    have he' := congrArg Fin.val he
    change r.val + (n - 1 - c.val) = s.val + (n - 1 - d.val) at he'
    have hc := c.isLt
    have hd := d.isLt
    rcases lt_trichotomy r.val s.val with hl | hl | hl
    · exact (hA ⟨r, s, c, d, hl, by change c.val < d.val; omega, hp', hq'⟩).elim
    · have hcd : c.val = d.val := by omega
      exact Prod.ext (Fin.ext hl) (Fin.ext hcd)
    · exact (hA ⟨s, r, d, c, hl, by change d.val < c.val; omega, hq', hp'⟩).elim
  simpa only [Finset.card_univ, Fintype.card_fin] using hcard

theorem target_lemma : lemma_furedi_hajnal_i2_staircase_bound_spec := by
  intro n _ A hA
  exact staircase_card A hA

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
