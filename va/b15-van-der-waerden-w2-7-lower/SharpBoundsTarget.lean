import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
namespace SharpBounds

/-- Airtight Mathlib-bound spec: Van der Waerden number `W(2, 7) ≥ N`: there exists a 2-coloring
    of `{1, ..., ⌊N⌋ - 1}` with no monochromatic 7-term arithmetic progression (known `W(2, 7) ≥ 3704`). -/
def B15VanDerWaerdenW27LowerBound (N : ℝ) : Prop :=
  ∃ c : ℕ → Fin 2, ∀ a d : ℕ, 1 ≤ a → 1 ≤ d → ((a + 6 * d : ℕ) : ℝ) < N →
    ¬ (∀ j < 7, c (a + j * d) = c a)

end SharpBounds
namespace SharpBounds
private def bits0 : ℕ := 0xe9d3b24b8f59709bd5af77827a40d2caa762c8af2f7b91082f886055e608e098987e7d1de495ccea49ee2f9f864641c419ea81847d042277bd3d44d1b954d2c097907bbd6af643a6bc749372e5f4e9d925c7acb84dead7bbc13d20696553b1645797bdc88417c4302af304704c4c3f3e8ef24ae67524f717cfc32320e20cf540c23e82113bde9ea268dcaa69604bc83ddeb57b21d35e3a49b972fa74ec92e3d65c26f56bdde09e9034b2a9d8b22bcbdee4420be2181579823826261f9f477925733a927b8be7e1919071067aa0611f41089def4f51346e5534b025e41eef5abd90e9af1d24dcb97d3a764971eb2e137ab5eef04f481a5954ec5915e5ef722105f10c0abcc11c13130fcfa3bc92b99d493dc5f3f0c8c838833d50308fa0844ef7a7a89a372a9a5812f20f77ad5ec874d78e926e5cbe9d3b24b8f59709bd5af77827a40d2caa762c8af2f7b91082f886055e608e098987e7d1de495ccea49ee2f9f864641c419ea81847d042277bd3d44d1b954d2c097907bbd6af643a6bc749372e5f4e9d925c7acb84dead7bbc13d20696553b1645797bdc88417c4302af304704c4c3f3e8ef24ae67524f717cfc32320e20cf540c23e82113bde9ea268dcaa69604bc83ddeb57b21d35e3a49b972c
private def bits1 : ℕ := 0x162c4db470a68f642a50887d85bf2d35589d3750d0846ef7d0779faa19f71f67678182e21b6a3315b611d06079b9be3be6157e7b82fbdd8842c2bb2e46ab2d3f686f84429509bc59438b6c8d1a0b1626da385347b21528443ec2df969aac4e9ba86842377be83bcfd50cfb8fb3b3c0c1710db5198adb08e8303cdcdf1df30abf3dc17deec421615d972355969fb437c2214a84de2ca1c5b6468d058b136d1c29a3d90a94221f616fcb4d56274dd434211bbdf41de7ea867dc7d9d9e060b886da8cc56d8474181e6e6f8ef9855f9ee0bef76210b0aecb91aacb4fda1be110a5426f1650e2db234682c589b68e14d1ec854a110fb0b7e5a6ab13a6ea1a108ddefa0ef3f5433ee3ececf0305c436d4662b6c23a0c0f3737c77cc2afcf705f7bb108585765c8d565a7ed0df08852a1378b28716d91a34162c4db470a68f642a50887d85bf2d35589d3750d0846ef7d0779faa19f71f67678182e21b6a3315b611d06079b9be3be6157e7b82fbdd8842c2bb2e46ab2d3f686f84429509bc59438b6c8d1a0b1626da385347b21528443ec2df969aac4e9ba86842377be83bcfd50cfb8fb3b3c0c1710db5198adb08e8303cdcdf1df30abf3dc17deec421615d972355969fb437c2214a84de2ca1c5b6468d2
private def mask (t : Fin 2) : ℕ := if t = 0 then bits0 else bits1
private def color (n : ℕ) : Fin 2 := if bits0.testBit n then 0 else 1
set_option maxRecDepth 4000 in
private theorem chosen {n : ℕ} (hn : 1 ≤ n) (hN : n < 3704) : (mask (color n)).testBit n = true := by
  have hcover : (1 ||| bits0 ||| bits1 : ℕ) = 2^3704-1 := by rw [← Nat.one_shiftLeft]; decide
  have hc := congrArg (fun m : ℕ => m.testBit n) hcover
  have ho : (1:ℕ).testBit n = false := by
    cases h : (1:ℕ).testBit n with
    | false => rfl
    | true => exact False.elim (by have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h; omega)
  simp only [Nat.testBit_or,Nat.testBit_two_pow_sub_one,hN,decide_true,ho,Bool.false_or] at hc
  unfold color mask
  by_cases h0 : bits0.testBit n = true <;> simp_all
private def hits (m d : ℕ) : ℕ := m &&& (m >>> (1*d)) &&& (m >>> (2*d)) &&& (m >>> (3*d)) &&& (m >>> (4*d)) &&& (m >>> (5*d)) &&& (m >>> (6*d))
set_option maxRecDepth 4000 in
private theorem noHits (t : Fin 2) (d : ℕ) (hd : 1 ≤ d) (hh : d ≤ 617) : hits (mask t) d = 0 := by
  have table (t : Fin 2) : (List.range 617).all (fun i => hits (mask t) (i+1) == 0) = true := by
    fin_cases t <;> decide
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h := List.all_eq_true.mp (table t) q (List.mem_range.mpr (by omega))
  exact eq_of_beq h

theorem target_bound : B15VanDerWaerdenW27LowerBound 3704 := by
  refine ⟨color, ?_⟩
  intro a d ha hd hN hm
  have hN' : a + 6*d < 3704 := by exact_mod_cast hN
  let t := color a
  have h0 : (mask t).testBit a = true := chosen ha (by omega)
  have e1 : color (a+1*d) = t := by simpa [t] using hm 1 (by decide)
  have h1 : (mask t).testBit (1*d+a) = true := by
    rw [Nat.add_comm, ← e1]
    exact chosen (by omega) (by omega)
  have e2 : color (a+2*d) = t := by simpa [t] using hm 2 (by decide)
  have h2 : (mask t).testBit (2*d+a) = true := by
    rw [Nat.add_comm, ← e2]
    exact chosen (by omega) (by omega)
  have e3 : color (a+3*d) = t := by simpa [t] using hm 3 (by decide)
  have h3 : (mask t).testBit (3*d+a) = true := by
    rw [Nat.add_comm, ← e3]
    exact chosen (by omega) (by omega)
  have e4 : color (a+4*d) = t := by simpa [t] using hm 4 (by decide)
  have h4 : (mask t).testBit (4*d+a) = true := by
    rw [Nat.add_comm, ← e4]
    exact chosen (by omega) (by omega)
  have e5 : color (a+5*d) = t := by simpa [t] using hm 5 (by decide)
  have h5 : (mask t).testBit (5*d+a) = true := by
    rw [Nat.add_comm, ← e5]
    exact chosen (by omega) (by omega)
  have e6 : color (a+6*d) = t := by simpa [t] using hm 6 (by decide)
  have h6 : (mask t).testBit (6*d+a) = true := by
    rw [Nat.add_comm, ← e6]
    exact chosen (by omega) (by omega)
  have hz := congrArg (fun m : ℕ => m.testBit a) (noHits t d hd (by omega))
  simp only [hits,Nat.testBit_and,Nat.testBit_shiftRight,Nat.zero_testBit,h0,h1,h2,h3,h4,h5,h6,Bool.and_self] at hz
  contradiction
end SharpBounds
#print axioms SharpBounds.target_bound
