import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_lonely_runner_two_speeds/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Wills–Cusick Lonely Runner Theorem for k = 1 (Gap ≥ 1/2) and k = 2 Runners (Gap ≥ 1/3) (`lemma-lonely-runner-two-speeds`): Exact verification of the Lonely Runner Conjecture at k = 1 and k = 2 distinct positive integer speeds: dividing out gcd(v₁, v₂) yields coprime speeds where t = 1/(v₁ + v₂) or 1/3-grid witnesses achieve exact distance >= 1/3 from Z. -/
def lemma_lonely_runner_two_speeds_spec : Prop :=
  ∀ v₁ v₂ : ℕ, 1 ≤ v₁ → 1 ≤ v₂ → v₁ ≠ v₂ →
    ∃ t : ℝ, 0 < t ∧
      (∀ m : ℤ, (1 / 3 : ℝ) ≤ |t * (v₁ : ℝ) - (m : ℝ)|) ∧
      (∀ m : ℤ, (1 / 3 : ℝ) ≤ |t * (v₂ : ℝ) - (m : ℝ)|)

theorem target_lemma : lemma_lonely_runner_two_speeds_spec := by
  intro a b ha hb hab
  obtain ⟨u,v,hcop,ha',hb'⟩ := Nat.exists_coprime a b
  let g := a.gcd b
  change a = u*g at ha'
  change b = v*g at hb'
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hu : 0 < u := by
    by_contra! h
    have hz : u = 0 := by omega
    simp only [hz,zero_mul] at ha'
    omega
  have hv : 0 < v := by
    by_contra! h
    have hz : v = 0 := by omega
    simp only [hz,zero_mul] at hb'
    omega
  have huv : u ≠ v := by
    intro he
    exact hab (by rw [ha',hb',he])
  let s := u+v
  have hs : 3 ≤ s := by dsimp [s]; omega
  letI : NeZero s := ⟨by omega⟩
  let r := s/2
  have hr₀ : 0 < r := by dsimp [r]; omega
  have hr : r < s := by dsimp [r]; omega
  let U : (ZMod s)ˣ := ZMod.unitOfCoprime u (Nat.coprime_self_add_right.mpr hcop)
  let k := (((↑(U⁻¹) : ZMod s) * (r : ZMod s))).val
  have he : ((u*k : ℕ) : ZMod s) = (r : ZMod s) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime u (Nat.coprime_self_add_right.mpr hcop)]
    change (U : ZMod s)*((↑(U⁻¹) : ZMod s)*(r : ZMod s)) = _
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hmod : u*k%s = r := by
    have hm := (ZMod.natCast_eq_natCast_iff' (u*k) r s).mp he
    rwa [Nat.mod_eq_of_lt hr] at hm
  have hk : 0 < k := by
    by_contra! h
    have hk' : k = 0 := by omega
    rw [hk',mul_zero,Nat.zero_mod] at hmod
    omega
  let q := u*k/s
  have hnat : u*k = r+s*q := by
    have hh := Nat.mod_add_div (u*k) s
    rw [hmod] at hh
    exact hh.symm
  let t : ℝ := (k:ℝ)/((s:ℝ)*(g:ℝ))
  let frac : ℝ := (r:ℝ)/s
  have hsr : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hgr : (0:ℝ) < g := by exact_mod_cast hg
  have hlow : (1/3:ℝ) ≤ frac := by
    apply (le_div_iff₀ hsr).2
    have hrn : s ≤ 3*r := by dsimp [r]; omega
    have hrq : (s:ℝ) ≤ 3*(r:ℝ) := by exact_mod_cast hrn
    linarith
  have hhigh : frac ≤ (2/3:ℝ) := by
    apply (div_le_iff₀ hsr).2
    have hrn : 3*r ≤ 2*s := by dsimp [r]; omega
    have hrq : (3:ℝ)*(r:ℝ) ≤ 2*(s:ℝ) := by exact_mod_cast hrn
    linarith
  have hta : t*(a:ℝ) = q + frac := by
    have hcast : (u:ℝ)*(k:ℝ) = (r:ℝ)+(s:ℝ)*(q:ℝ) := by exact_mod_cast hnat
    rw [ha',Nat.cast_mul]
    change (k:ℝ)/((s:ℝ)*(g:ℝ))*((u:ℝ)*(g:ℝ)) = (q:ℝ)+(r:ℝ)/s
    field_simp [ne_of_gt hsr, ne_of_gt hgr]
    linear_combination hcast
  have htb : t*(b:ℝ) = k - q - frac := by
    have htotal : t*(a:ℝ)+t*(b:ℝ) = k := by
      rw [←mul_add,ha',hb',Nat.cast_mul,Nat.cast_mul,←add_mul,←Nat.cast_add]
      exact div_mul_cancel₀ _ (ne_of_gt (mul_pos hsr hgr))
    linarith
  have hgap (m : ℤ) : (1/3:ℝ) ≤ |frac-(m:ℝ)| := by
    rcases le_or_gt m 0 with hm | hm
    · have hmr : (m:ℝ) ≤ 0 := by exact_mod_cast hm
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hmr : (1:ℝ) ≤ m := by exact_mod_cast (show (1:ℤ) ≤ m by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
  refine ⟨t,div_pos (by exact_mod_cast hk) (mul_pos hsr hgr),?_,?_⟩
  · intro m
    rw [hta]
    convert hgap (m-(q:ℤ)) using 2
    push_cast
    ring
  · intro m
    rw [htb,←abs_neg]
    convert hgap ((k:ℤ)-(q:ℤ)-m) using 2
    push_cast
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
