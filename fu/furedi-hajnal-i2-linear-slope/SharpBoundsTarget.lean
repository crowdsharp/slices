import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.FurediHajnalI2LinearSlopeBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : FurediHajnalI2LinearSlopeBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fu/furedi-hajnal-i2-linear-slope/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Füredi–Hajnal 2×2 Identity-Avoiding Matrix Linear Density Slope (ex(n, I₂) / n ≤ C) (`furedi-hajnal-i2-linear-slope`):
    Smallest universal constant C > 0 such that every n × n binary matrix avoiding I₂ has at most C · n ones for all n ≥ 1. -/
def FurediHajnalI2LinearSlopeBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (A : Fin n → Fin n → Bool),
      (¬ ∃ r1 r2 c1 c2 : Fin n, r1 < r2 ∧ c1 < c2 ∧ A r1 c1 = true ∧ A r2 c2 = true) →
      ((Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = true)).card : ℝ) ≤ C * (n : ℝ)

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

theorem target_bound : FurediHajnalI2LinearSlopeBound (2) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn A hA
  have h := staircase_card A hA
  have hnat : (Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = true)).card ≤ 2 * n := by
    omega
  exact_mod_cast hnat

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
