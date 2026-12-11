import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24ManinCayley27LinesCubicBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24ManinCayley27LinesCubicBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b24-manin-cayley-27-lines-cubic/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: the Fermat cubic surface `x₀³ + x₁³ + x₂³ + x₃³ = 0` over `ℂ`
    contains at least `27` distinct projective lines (`C = 27` exact Cayley–Salmon count). -/
def B24ManinCayley27LinesCubicBound (C : ℝ) : Prop :=
  ∃ L : Finset ((Fin 4 → ℂ) × (Fin 4 → ℂ)),
    (L.card : ℝ) = C ∧ C = 27 ∧
    ∀ p ∈ L, (∀ s t : ℂ,
      (s * p.1 0 + t * p.2 0) ^ 3 + (s * p.1 1 + t * p.2 1) ^ 3 +
      (s * p.1 2 + t * p.2 2) ^ 3 + (s * p.1 3 + t * p.2 3) ^ 3 = 0)

private noncomputable def rootPhase (a : ZMod 3) : ℂ :=
  2*Real.pi*Complex.I*((a.val:ℝ)/3)

private noncomputable def cubicRoot (a : ZMod 3) : ℂ := Complex.exp (rootPhase a)

private theorem cubicRoot_cube (a : ZMod 3) : cubicRoot a ^ 3 = 1 := by
  rw [cubicRoot,← Complex.exp_nat_mul]
  have he : (↑(3:ℕ):ℂ)*rootPhase a = (a.val:ℂ)*(2*Real.pi*Complex.I) := by
    unfold rootPhase
    push_cast
    ring
  rw [he,Complex.exp_nat_mul_two_pi_mul_I]

private theorem cubicRoot_ne_zero (a : ZMod 3) : cubicRoot a ≠ 0 := Complex.exp_ne_zero _

private theorem cubicRoot_val_eq {a b : ZMod 3} (h : a.val≤b.val) (he : cubicRoot a=cubicRoot b) :
    a.val=b.val := by
  have hex := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp he.symm
  have hs : rootPhase b-rootPhase a = 2*Real.pi*Complex.I*((b.val-a.val:ℕ):ℂ)/3 := by
    unfold rootPhase
    push_cast [Nat.cast_sub h]
    ring
  rw [hs] at hex
  have hd := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (N:=3) (by decide)).mp hex
  have ha := a.val_lt
  have hb := b.val_lt
  omega

private theorem cubicRoot_inj : Function.Injective cubicRoot := by
  intro a b he
  apply ZMod.val_injective 3
  rcases le_total a.val b.val with h|h
  · exact cubicRoot_val_eq h he
  · exact (cubicRoot_val_eq h he.symm).symm
private abbrev LineIndex := Fin 3 × ZMod 3 × ZMod 3

private noncomputable def cubicLine (k : Fin 3) (a b : ZMod 3) :
    (Fin 4 → ℂ) × (Fin 4 → ℂ) :=
  if k=0 then
    (![1,-cubicRoot a,0,0],![0,0,1,-cubicRoot b])
  else if k=1 then
    (![1,0,-cubicRoot a,0],![0,1,0,-cubicRoot b])
  else
    (![1,0,0,-cubicRoot a],![0,1,-cubicRoot b,0])

private theorem cubicLine_fst (k i : Fin 3) (a b : ZMod 3) :
    (cubicLine k a b).1 i.succ = if i=k then -cubicRoot a else 0 := by
  fin_cases k <;> fin_cases i <;> norm_num [cubicLine]

private def otherIndex (k : Fin 3) : Fin 4 :=
  if k=2 then 2 else 3

private theorem cubicLine_snd (k : Fin 3) (a b : ZMod 3) :
    (cubicLine k a b).2 (otherIndex k)=-cubicRoot b := by
  fin_cases k <;> norm_num [cubicLine,otherIndex]

private theorem cubicLine_injective :
    Function.Injective (fun x : LineIndex => cubicLine x.1 x.2.1 x.2.2) := by
  rintro ⟨k,a,b⟩ ⟨k',a',b'⟩ he
  have h₁ := congrFun (congrArg Prod.fst he) k.succ
  change (cubicLine k a b).1 k.succ = (cubicLine k' a' b').1 k.succ at h₁
  rw [cubicLine_fst,cubicLine_fst,ite_eq_left (rfl : k=k)] at h₁
  have hk : k=k' := by
    by_contra hn
    rw [ite_eq_right hn,neg_eq_zero] at h₁
    exact cubicRoot_ne_zero _ h₁
  subst k'
  have ha : a=a' := cubicRoot_inj (neg_inj.mp (by simpa only [ite_true,ite_eq_left (rfl : k=k)] using h₁))
  have h₂ := congrFun (congrArg Prod.snd he) (otherIndex k)
  change (cubicLine k a b).2 (otherIndex k) = (cubicLine k a' b').2 (otherIndex k) at h₂
  rw [cubicLine_snd,cubicLine_snd] at h₂
  have hb : b=b' := cubicRoot_inj (neg_inj.mp h₂)
  rw [ha,hb]

private theorem cubicLine_on (k : Fin 3) (a b : ZMod 3) (s t : ℂ) :
    let p := cubicLine k a b
    (s*p.1 0+t*p.2 0)^3+(s*p.1 1+t*p.2 1)^3+
      (s*p.1 2+t*p.2 2)^3+(s*p.1 3+t*p.2 3)^3=0 := by
  have ha := cubicRoot_cube a
  have hb := cubicRoot_cube b
  fin_cases k <;> norm_num [cubicLine] <;>
    linear_combination -s^3*ha-t^3*hb

theorem target_bound : B24ManinCayley27LinesCubicBound (27.0) := by
  classical
  let f (x : LineIndex) := cubicLine x.1 x.2.1 x.2.2
  let L := Finset.univ.image f
  have hcard : L.card=27 := by
    change (Finset.univ.image (fun i : LineIndex => cubicLine i.1 i.2.1 i.2.2)).card=27
    rw [Finset.card_image_of_injective _ cubicLine_injective,Finset.card_univ]
    norm_num [LineIndex,Fintype.card_prod,Fintype.card_fin,ZMod.card]
  refine ⟨L,?_,by norm_num,?_⟩
  · rw [hcard]
    norm_num
  · intro p hp s t
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact cubicLine_on i.1 i.2.1 i.2.2 s t

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
