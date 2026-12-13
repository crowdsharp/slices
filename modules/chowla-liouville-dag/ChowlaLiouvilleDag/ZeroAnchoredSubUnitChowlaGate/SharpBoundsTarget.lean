import ChowlaLiouvilleDag.Specs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace ChowlaLiouvilleDag.ZeroAnchoredSubUnitChowlaGate


theorem zero_anchor_subunit_chowla_gate_ok : ChowlaLiouvilleDag.Specs.ZeroAnchoredSubUnitChowlaGateSpec := by
  intro large translation tail k hk h hmono ε hε
  by_cases hlarge : 1 ≤ ε
  · exact large k hk h hmono ε hlarge
  let i0 : Fin k := ⟨0, by omega⟩
  let a := h i0
  let shift (i : Fin k) := h i - a
  have hmin (i : Fin k) : a ≤ h i := hmono.monotone (by change 0 ≤ i.val; omega)
  have hshift : StrictMono shift := by
    intro i j hij
    have hh := hmono hij
    have hi := hmin i
    have hj := hmin j
    dsimp [shift]
    omega
  have hzero : shift ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk⟩ = 0 := Nat.sub_self _
  obtain ⟨M, htail⟩ := tail k hk shift hshift hzero (ε/2) (by linarith) (by linarith)
  refine ⟨max M (Nat.ceil (4*(a : ℝ)/ε)), ?_⟩
  intro N hN
  have hdiff := translation k hk h N
  change |(∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, Specs.liouvilleSign (n + h i)) -
      (∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, Specs.liouvilleSign (n + shift i))| ≤ 2*(a : ℝ) at hdiff
  have hb := htail N ((le_max_left _ _).trans hN)
  have hceil : 4*(a : ℝ)/ε ≤ (N : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (le_max_right M (Nat.ceil (4*(a : ℝ)/ε))).trans hN)
  have hmul := (div_le_iff₀ hε).mp hceil
  let F := ∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, Specs.liouvilleSign (n + h i)
  let H := ∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, Specs.liouvilleSign (n + shift i)
  change |F| ≤ ε*(N : ℝ)
  have htri : |F| ≤ |F-H|+|H| := by
    calc
      _ = |F-H+H| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  change |H| ≤ (ε/2)*(N : ℝ) at hb
  change |F-H| ≤ 2*(a : ℝ) at hdiff
  linarith only [htri, hdiff, hb, hmul]

end ChowlaLiouvilleDag.ZeroAnchoredSubUnitChowlaGate
