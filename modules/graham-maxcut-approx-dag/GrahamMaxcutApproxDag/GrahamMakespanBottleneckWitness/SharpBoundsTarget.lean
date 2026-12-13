import GrahamMaxcutApproxDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace GrahamMaxcutApproxDag.GrahamMakespanBottleneckWitness


theorem graham_makespan_ok : GrahamMaxcutApproxDag.Specs.GrahamMakespanBottleneckWitnessSpec := by
  classical
  intro m n p start last OPT hm _ hp hload hstart hmax j
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := by linarith
  have herase := Finset.sum_erase_add Finset.univ p (Finset.mem_univ last)
  have hfinish : start last + p last ≤ (2 - (1 : ℝ) / m) * OPT := by
    apply (mul_le_mul_iff_right₀ hmpos).mp
    calc
      _ ≤ (m : ℝ) * OPT + ((m : ℝ) - 1) * p last := by nlinarith only [hload, hstart, herase]
      _ ≤ (m : ℝ) * OPT + ((m : ℝ) - 1) * OPT := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hp last).2 (sub_nonneg.mpr hm'))
      _ = _ := by field_simp; ring
  exact (hmax j).trans hfinish

end GrahamMaxcutApproxDag.GrahamMakespanBottleneckWitness
