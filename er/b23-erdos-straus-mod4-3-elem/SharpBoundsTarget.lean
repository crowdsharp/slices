/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23ErdosStrausMod43ElemBound (c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23ErdosStrausMod43ElemBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/b23-erdos-straus-mod4-3-elem/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- @donor: erdos-straus-mod24-elimination | Explicit Egyptian-fraction formulas covering all n≥2 whose residue mod 24 differs from 1. -/
section CrowdSharpDonor
namespace CrowdSharpEgyptianFractions

abbrev HasFour (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

theorem ofCleared {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : 4*x*y*z = n*(x*y + x*z + y*z)) : HasFour n := by
  refine ⟨x,y,z,hx,hy,hz,?_⟩
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast hz.ne'
  have he' : (4 : ℚ)*x*y*z = n*((x : ℚ)*y+x*z+y*z) := by exact_mod_cast he
  field_simp [hn',hx',hy',hz']
  linear_combination he'

theorem mod24 (n : ℕ) (hn : 2 ≤ n) (hm : n % 24 ≠ 1) : HasFour n := by
  by_cases h₂ : n % 2 = 0
  · obtain ⟨k, rfl⟩ := show ∃ k : ℕ, n = 2*k from ⟨n/2, by omega⟩
    exact ofCleared (by omega) (by omega : 0 < k) (by omega : 0 < 2*k)
      (by omega : 0 < 2*k) (by ring)
  by_cases h₃ : n % 3 = 0
  · obtain ⟨k, rfl⟩ := show ∃ k : ℕ, n = 3*k from ⟨n/3, by omega⟩
    exact ofCleared (by omega) (by omega : 0 < k) (by omega : 0 < 6*k)
      (by omega : 0 < 6*k) (by ring)
  by_cases h₃' : n % 3 = 2
  · obtain ⟨k, rfl⟩ := show ∃ k : ℕ, n = 3*k+2 from ⟨n/3, by omega⟩
    exact ofCleared (by positivity) (by positivity : 0 < k+1) (by positivity : 0 < 3*k+2)
      (by positivity : 0 < (3*k+2)*(k+1)) (by ring)
  by_cases h₄ : n % 4 = 3
  · obtain ⟨k, rfl⟩ := show ∃ k : ℕ, n = 4*k+3 from ⟨n/4, by omega⟩
    exact ofCleared (by positivity) (by positivity : 0 < k+1)
      (by positivity : 0 < 2*(4*k+3)*(k+1))
      (by positivity : 0 < 2*(4*k+3)*(k+1)) (by ring)
  have h₈ : n % 8 = 5 := by omega
  obtain ⟨k, rfl⟩ := show ∃ k : ℕ, n = 8*k+5 from ⟨n/8, by omega⟩
  exact ofCleared (by positivity) (by positivity : 0 < 2*k+2)
    (by positivity : 0 < (8*k+5)*(k+1))
    (by positivity : 0 < (8*k+5)*(2*k+2)) (by ring)

example : HasFour 13 := mod24 13 (by decide) (by decide)

end CrowdSharpEgyptianFractions
end CrowdSharpDonor
/- @end_donor -/

namespace SharpBounds

/-- Airtight Mathlib-bound spec: at least fraction `c` of residue classes mod 24 (`c = 23/24`)
    satisfy the Erdős–Straus equation `4/n = 1/x + 1/y + 1/z` for all `n ≥ 2` in those classes. -/
def B23ErdosStrausMod43ElemBound (c : ℝ) : Prop :=
  ∃ S : Finset (Fin 24),
    c ≤ (S.card : ℝ) / 24 ∧
    ∀ r ∈ S, ∀ n : ℕ, 2 ≤ n → n % 24 = r.1 →
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

theorem target_bound : B23ErdosStrausMod43ElemBound (23/24) := by
  let S : Finset (Fin 24) := Finset.univ.erase 1
  have hc : S.card = 23 := by decide
  refine ⟨S, by rw [hc]; norm_num, ?_⟩
  intro r hr n hn he
  apply CrowdSharpEgyptianFractions.mod24 n hn
  intro h
  have hr1 : r = 1 := Fin.ext (by simpa using he.symm.trans h)
  exact (Finset.mem_erase.mp hr).1 hr1

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
