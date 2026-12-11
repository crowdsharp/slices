import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b48-vdw-w-6-2-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Van der Waerden number W(6; 2) lower bound specification. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (N : ℕ) (c : ℕ → Fin 2),
    C ≤ (N : ℝ) + 1 ∧
    ¬ ∃ (a d : ℕ) (col : Fin 2), 0 < d ∧ a + (6 - 1) * d < N ∧
      ∀ j < 6, c (a + j * d) = col

private def apBits (m d : ℕ) : ℕ → ℕ
  | 0 => m
  | r+1 => apBits m d r &&& (m >>> ((r+1)*d))

private theorem testBit_apBits (m a d r : ℕ)
    (h : ∀ j ≤ r, m.testBit (a+j*d) = true) : (apBits m d r).testBit a = true := by
  induction r with
  | zero => simpa only [apBits,zero_mul,add_zero] using h 0 le_rfl
  | succ r ih =>
    rw [apBits,Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_comm _ a]
    rw [Bool.and_eq_true]
    exact ⟨ih (fun j hj => h j (Nat.le_succ_of_le hj)),h _ le_rfl⟩
private def oneMask : ℕ := 21479450956144527784938639261946862580114883969542981895199259185541258888228557587668855739062798312488056001196377410872329623357058920287159131220367286945623891166081562434600787436380289266310097344955395355792371622518283510819996524595109100034229241238793564932351084510686335385007240193285420736797072510965845788543185692121841981
private def zeroMask : ℕ := 7689787846215563172718408829562826183091509150002382031781425843927133386671858939977620977054093449442335552145254023827901455913798008848322520510270561758744925672888918509608207999818877222152375957953419990967480681022343825009284391693409816498716316341140919488246374616508856951129122697229872020934625636411566312851790980245929666
set_option maxRecDepth 4096 in
set_option exponentiation.threshold 2048 in
private theorem zeroMask_eq : zeroMask = (2^1131-1) ^^^ oneMask := by rfl
private def colors (i : ℕ) : Fin 2 := if oneMask.testBit i then 1 else 0

set_option maxRecDepth 4096 in
private theorem checked_shifts :
    (List.range 226).all (fun d =>
      decide (apBits oneMask (d+1) 5 = 0 ∧ apBits zeroMask (d+1) 5 = 0)) = true := by rfl

theorem target_bound : target_pred (1132) := by
  refine ⟨1131,colors,by norm_num,?_⟩
  rintro ⟨a,d,col,hd,hroom,hcol⟩
  change a + 5*d < 1131 at hroom
  have hchecked := List.all_eq_true.mp checked_shifts (d-1) (List.mem_range.mpr (by omega))
  rw [show d-1+1=d by omega] at hchecked
  have hclean : apBits oneMask d 5 = 0 ∧ apBits zeroMask d 5 = 0 := of_decide_eq_true hchecked
  fin_cases col
  · have hAP : False := by
      have hbits : ∀ j ≤ 5, zeroMask.testBit (a+j*d) = true := by
        intro j hj
        have hjN := (Nat.add_le_add_left (Nat.mul_le_mul_right d hj) a).trans_lt hroom
        have h := hcol j (by omega)
        have hbit : oneMask.testBit (a+j*d) = false := by
          cases hh : oneMask.testBit (a+j*d)
          · rfl
          · have he : (1 : Fin 2) = 0 := by simpa [colors,hh] using h
            exact ((by decide : (1 : Fin 2) ≠ 0) he).elim
        rw [zeroMask_eq,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true hjN,hbit]
        rfl
      have h := testBit_apBits zeroMask a d 5 hbits
      rw [hclean.2,Nat.zero_testBit] at h
      contradiction
    exact hAP
  · have hbits : ∀ j ≤ 5, oneMask.testBit (a+j*d) = true := by
      intro j hj
      have h := hcol j (by omega)
      cases hh : oneMask.testBit (a+j*d)
      · have he : (0 : Fin 2) = 1 := by simpa [colors,hh] using h
        exact ((by decide : (0 : Fin 2) ≠ 1) he).elim
      · rfl
    have h := testBit_apBits oneMask a d 5 hbits
    rw [hclean.1,Nat.zero_testBit] at h
    contradiction

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
