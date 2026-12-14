import HadwigerNelsonSixDag.Specs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Basic

open scoped Classical

namespace HadwigerNelsonSixDag.RationalPlaneTwoColorableWitness

private abbrev Point := Fin 2 → ℚ

private structure OddCoordinates (p q : Point) where
  den : ℕ
  odd : den % 2 = 1
  hor : ℤ
  ver : ℤ
  hor_eq : (hor : ℚ) = (den : ℚ) * (p 0 - q 0)
  ver_eq : (ver : ℚ) = (den : ℚ) * (p 1 - q 1)

private def identity (p : Point) : OddCoordinates p p :=
  ⟨1,rfl,0,0,by simp,by simp⟩

private def reverse {p q : Point} (a : OddCoordinates p q) : OddCoordinates q p :=
  ⟨a.den,a.odd,-a.hor,-a.ver,by push_cast; rw [a.hor_eq]; ring,
    by push_cast; rw [a.ver_eq]; ring⟩

private def combine {p q r : Point} (a : OddCoordinates p q)
    (b : OddCoordinates q r) : OddCoordinates p r where
  den := a.den*b.den
  odd := by rw [Nat.mul_mod,a.odd,b.odd]
  hor := (b.den : ℤ)*a.hor+(a.den : ℤ)*b.hor
  ver := (b.den : ℤ)*a.ver+(a.den : ℤ)*b.ver
  hor_eq := by push_cast; rw [a.hor_eq,b.hor_eq]; ring
  ver_eq := by push_cast; rw [a.ver_eq,b.ver_eq]; ring

private def equivalence : Setoid Point where
  r p q := Nonempty (OddCoordinates p q)
  iseqv := ⟨fun p => ⟨identity p⟩, fun ⟨a⟩ => ⟨reverse a⟩,
    fun ⟨a⟩ ⟨b⟩ => ⟨combine a b⟩⟩

private def coordParity {p q : Point} (a : OddCoordinates p q) : ℤ :=
  (a.hor+a.ver)%2

private theorem odd_mul {d : ℕ} (hd : d%2=1) (a : ℤ) :
    ((d : ℤ)*a)%2 = a%2 := by
  have hd' : (d : ℤ)%2=1 := by exact_mod_cast hd
  rw [Int.mul_emod,hd',one_mul,Int.emod_emod]

private theorem parity_unique {p q : Point} (a b : OddCoordinates p q) :
    coordParity a = coordParity b := by
  have h : (b.den : ℤ)*(a.hor+a.ver) = (a.den : ℤ)*(b.hor+b.ver) := by
    exact_mod_cast (show (b.den : ℚ)*((a.hor : ℚ)+a.ver) =
      (a.den : ℚ)*((b.hor : ℚ)+b.ver) by
        rw [a.hor_eq,a.ver_eq,b.hor_eq,b.ver_eq]
        ring)
  have hm := congrArg (fun z : ℤ => z%2) h
  simpa only [coordParity,odd_mul b.odd,odd_mul a.odd] using hm

private theorem parity_combine {p q r : Point} (a : OddCoordinates p q)
    (b : OddCoordinates q r) :
    coordParity (combine a b) = (coordParity a+coordParity b)%2 := by
  unfold coordParity
  change ((b.den : ℤ)*a.hor+(a.den : ℤ)*b.hor+
    ((b.den : ℤ)*a.ver+(a.den : ℤ)*b.ver))%2 = _
  rw [show (b.den : ℤ)*a.hor+(a.den : ℤ)*b.hor+
      ((b.den : ℤ)*a.ver+(a.den : ℤ)*b.ver) =
      (b.den : ℤ)*(a.hor+a.ver)+(a.den : ℤ)*(b.hor+b.ver) by ring]
  rw [Int.add_emod,odd_mul b.odd,odd_mul a.odd]

private theorem sq_mod_four (a : ℤ) : a^2%4 = a%2 := by
  rw [pow_two, Int.mul_emod, show a%2=(a%4)%2 by omega]
  have hl : 0 ≤ a%4 := Int.emod_nonneg _ (by decide)
  have hu : a%4 < 4 := Int.emod_lt_of_pos _ (by decide)
  interval_cases (a%4) <;> decide

private theorem numerator (x : ℚ) : (x.num : ℚ) = (x.den : ℚ)*x := by
  have h := (div_eq_iff (show (x.den : ℚ) ≠ 0 by exact_mod_cast x.den_ne_zero)).mp
    x.num_div_den
  simpa [mul_comm] using h

private theorem from_integral {p q : Point}
    (hUnit : (p 0-q 0)^2+(p 1-q 1)^2=1)
    (d : ℕ) (hd : 0<d) (a b : ℤ)
    (ha : (a : ℚ)=(d : ℚ)*(p 0-q 0))
    (hb : (b : ℚ)=(d : ℚ)*(p 1-q 1)) :
    ∃ w : OddCoordinates p q, coordParity w = 1 := by
  induction d using Nat.strong_induction_on generalizing a b with
  | ind d ih =>
    have hs : a^2+b^2=(d : ℤ)^2 := by
      exact_mod_cast (show (a:ℚ)^2+(b:ℚ)^2=(d:ℚ)^2 by
        rw [ha,hb]
        calc
          _ = (d:ℚ)^2*((p 0-q 0)^2+(p 1-q 1)^2) := by ring
          _ = _ := by rw [hUnit,mul_one])
    have hm : (a%2+b%2)%4 = (d : ℤ)%2 := by
      rw [← sq_mod_four a,← sq_mod_four b,← Int.add_emod,hs,sq_mod_four]
    by_cases hOdd : d%2=1
    · have hOdd' : (d:ℤ)%2=1 := by exact_mod_cast hOdd
      refine ⟨⟨d,hOdd,a,b,ha,hb⟩,?_⟩
      change (a+b)%2 = 1
      omega
    · have hEven : d%2=0 := by omega
      have hEven' : (d:ℤ)%2=0 := by exact_mod_cast hEven
      have hA : a/2*2=a := by omega
      have hB : b/2*2=b := by omega
      have hD : d/2*2=d := by omega
      have hHalf : 0 < d/2 := by omega
      have hlt : d/2 < d := by omega
      have hQ (x : ℚ) (i : ℤ) (hi : i/2*2=i) (hx : (i:ℚ)=(d:ℚ)*x) :
          (↑(i/2):ℚ)=(↑(d/2):ℚ)*x := by
        apply mul_right_cancel₀ (by decide : (2:ℚ) ≠ 0)
        calc
          _ = (i:ℚ) := by exact_mod_cast hi
          _ = (d:ℚ)*x := hx
          _ = _ := by
            have hDc : (↑(d/2):ℚ)*2=(d:ℚ) := by exact_mod_cast hD
            rw [← hDc]; ring
      exact ih _ hlt hHalf (a/2) (b/2) (hQ _ _ hA ha) (hQ _ _ hB hb)

private theorem edge_coordinates {p q : Point}
    (h : (p 0-q 0)^2+(p 1-q 1)^2=1) :
    ∃ w : OddCoordinates p q, coordParity w = 1 := by
  let x := p 0-q 0
  let y := p 1-q 1
  have hx := numerator x
  have hy := numerator y
  refine from_integral h (x.den*y.den) (Nat.mul_pos x.den_pos y.den_pos)
    (x.num*(y.den:ℤ)) (y.num*(x.den:ℤ)) ?_ ?_
  · push_cast
    change (x.num:ℚ)*(y.den:ℚ)=(x.den:ℚ)*(y.den:ℚ)*x
    rw [hx]
    ring
  · push_cast
    change (y.num:ℚ)*(x.den:ℚ)=(x.den:ℚ)*(y.den:ℚ)*y
    rw [hy]
    ring

private theorem parity_transport {p q r : Point} (h : r=q) (a : OddCoordinates p q) :
    coordParity (show OddCoordinates p r from h.symm ▸ a) = coordParity a := by
  subst r
  rfl

private noncomputable def representative (p : Point) : Point :=
  (Quotient.mk equivalence p).out

private noncomputable def toRepresentative (p : Point) :
    OddCoordinates p (representative p) :=
  Classical.choice (Quotient.exact ((Quotient.mk equivalence p).out_eq).symm)

private noncomputable def coloring (p : Point) : Fin 2 :=
  ⟨(coordParity (toRepresentative p)).toNat, by
    unfold coordParity
    omega⟩

theorem rat_plane_2col_ok : HadwigerNelsonSixDag.Specs.RationalPlaneTwoColorableWitnessSpec := by
  refine ⟨coloring,?_⟩
  intro p q hUnit hColor
  obtain ⟨a,ha⟩ := edge_coordinates hUnit
  have hClass : Quotient.mk equivalence p = Quotient.mk equivalence q :=
    Quotient.sound ⟨a⟩
  have hRep : representative p = representative q := congrArg Quotient.out hClass
  let b : OddCoordinates q (representative p) := hRep.symm ▸ toRepresentative q
  have hb : coordParity b = coordParity (toRepresentative q) := parity_transport hRep _
  have heq : coordParity (toRepresentative p) = coordParity (toRepresentative q) := by
    have hvals := congrArg Fin.val hColor
    change (coordParity (toRepresentative p)).toNat =
      (coordParity (toRepresentative q)).toNat at hvals
    unfold coordParity at *
    omega
  have h := (parity_unique (toRepresentative p) (combine a b)).trans (parity_combine a b)
  rw [ha,hb,heq] at h
  omega


end HadwigerNelsonSixDag.RationalPlaneTwoColorableWitness
