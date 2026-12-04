import Pass46WitnessChecker

namespace TwinBrunSieve.Certificate47
open Certificate43 Certificate44 Certificate45 Certificate46

/-- Literal checkpoints for the interval profile and derivative calculation. -/
structure ArithmeticTrace where
  pv : Box
  omv : Box
  pvo : Box
  cot : Box
  profile : Box
  twoV : Box
  omt : Box
  pmt : Box
  first : Box
  pp : Box
  ppv : Box
  ppvo : Box
  tt : Box
  last : Box
  slope : Box
  ratio : Box
  deriving DecidableEq, Repr

abbrev ArithmeticCheck (S : ℤ) (P V T C : Box) (a : ArithmeticTrace) : Prop :=
  a.pv = mul S P V ∧
  a.omv = sub (point S 1) V ∧
  a.pvo = mul S a.pv a.omv ∧
  a.cot = divide S C T ∧
  a.profile = add (mul S a.pvo a.cot) V ∧
  a.twoV = mul S (point S 2) V ∧
  a.omt = sub (point S 1) a.twoV ∧
  a.pmt = mul S P a.omt ∧
  a.first = add (point S 1) (mul S a.pmt a.cot) ∧
  a.pp = mul S P P ∧
  a.ppv = mul S a.pp V ∧
  a.ppvo = mul S a.ppv a.omv ∧
  a.tt = mul S T T ∧
  a.last = divide S a.ppvo a.tt ∧
  a.slope = sub a.first a.last ∧
  a.ratio = divide S a.slope V

/-- Checked local equations reproduce the original interval evaluators exactly. -/
theorem arithmeticCheck_sound {S : ℤ} {P V T C : Box} {a : ArithmeticTrace}
    (h : ArithmeticCheck S P V T C a) :
    a.profile = profileEval S P V T C ∧ a.ratio = ratioEval S P V T C ∧
      a.tt = mul S T T := by
  obtain ⟨hpv,homv,hpvo,hcot,hprofile,htwoV,homt,hpmt,hfirst,hpp,hppv,hppvo,
    htt,hlast,hslope,hratio⟩ := h
  refine ⟨?_,?_,htt⟩
  · rw [hprofile,hpvo,hpv,homv,hcot]
    rfl
  · rw [hratio,hslope,hfirst,hpmt,homt,htwoV,hcot,hlast,hppvo,hppv,hpp,homv,htt]
    rfl

structure CellTrace where
  width : Box
  omu : Box
  denominator : Box
  numerator : Box
  quotient : Box
  factor : Box
  qfactor : Box
  upper : Box
  deriving DecidableEq, Repr

abbrev CellCheck (S : ℤ) (A B L U Q : Box) (c : CellTrace) : Prop :=
  c.width = sub B A ∧
  c.omu = sub (point S 1) U ∧
  c.denominator = sub (point S 1) A ∧
  c.numerator = mul S A c.omu ∧
  c.quotient = divide S c.numerator c.denominator ∧
  c.factor = add L c.quotient ∧
  c.qfactor = mul S Q c.factor ∧
  c.upper = mul S c.width c.qfactor

theorem cellCheck_sound {S : ℤ} {A B L U Q : Box} {c : CellTrace}
    (h : CellCheck S A B L U Q c) :
    c.upper = cellUpperEval S A B L U Q ∧
      c.denominator = sub (point S 1) A := by
  obtain ⟨hw,ho,hd,hn,hq,hf,hqf,hu⟩ := h
  refine ⟨?_,hd⟩
  rw [hu,hw,hqf,hf,hq,hn,ho,hd]
  rfl

structure CachedEndpoint where
  endpoint : Endpoint
  arithmetic : ArithmeticTrace

structure FastWitness where
  left : CachedEndpoint
  right : CachedEndpoint
  row : Row
  cell : CellTrace

abbrev FastInequalities (w : FastWitness) : Prop :=
  w.left.endpoint.k = w.row.k ∧ w.right.endpoint.k = w.row.k+1 ∧
  1 ≤ w.row.k ∧ w.row.k ≤ 9999 ∧
  0 < w.left.endpoint.sinBox.lo ∧ 0 < w.right.endpoint.sinBox.lo ∧
  0 < w.right.arithmetic.tt.lo ∧ 0 < (meshV (w.row.k+1)).lo ∧
  w.row.lowerJ ≤ w.right.arithmetic.profile.lo ∧
  w.left.arithmetic.profile.hi ≤ w.row.upperJ ∧
  w.right.arithmetic.ratio.hi ≤ w.row.upperQ ∧
  0 ≤ w.row.lowerJ ∧ w.row.upperJ ≤ candidateScale ∧ w.row.upperQ ≤ 0 ∧
  0 < w.cell.denominator.lo ∧ w.cell.upper.hi ≤ w.row.upperIntegral

def checkFastWitness (w : FastWitness) : Bool :=
  checkEndpoint w.left.endpoint && checkEndpoint w.right.endpoint &&
  decide (ArithmeticCheck candidateScale candidatePi (meshV w.left.endpoint.k)
    w.left.endpoint.sinBox w.left.endpoint.cosBox w.left.arithmetic) &&
  decide (ArithmeticCheck candidateScale candidatePi (meshV w.right.endpoint.k)
    w.right.endpoint.sinBox w.right.endpoint.cosBox w.right.arithmetic) &&
  decide (CellCheck candidateScale (meshV w.row.k) (meshV (w.row.k+1))
    (exactScaled w.row.lowerJ) (exactScaled w.row.upperJ) (exactScaled w.row.upperQ) w.cell) &&
  decide (FastInequalities w)

theorem checkFastWitness_sound {w : FastWitness} (h : checkFastWitness w = true) :
    checkRow w.row = true := by
  simp only [checkFastWitness,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hal⟩,har⟩,hc⟩,hi⟩ := h
  have hla := arithmeticCheck_sound hal
  have hra := arithmeticCheck_sound har
  have hca := cellCheck_sound hc
  have hineq : WitnessInequalities w.left.endpoint w.right.endpoint w.row := by
    obtain ⟨hk,hk',hrest⟩ := hi
    have hprofileL := hla.1
    have hprofileR := hra.1
    have hratioR := hra.2.1
    simp only [hk] at hprofileL
    simp only [hk'] at hprofileR hratioR
    rw [hprofileL,hprofileR,hratioR,hra.2.2,hca.1,hca.2] at hrest
    exact ⟨hk,hk',hrest⟩
  apply checkWitness_sound (w := ⟨w.left.endpoint,w.right.endpoint,w.row⟩)
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ha,hb⟩,decide_eq_true hineq⟩

/-- Endpoints are reusable between adjacent cells: check each only once. -/
def checkCachedEndpoint (a : CachedEndpoint) : Bool :=
  checkEndpoint a.endpoint &&
  decide (ArithmeticCheck candidateScale candidatePi (meshV a.endpoint.k)
    a.endpoint.sinBox a.endpoint.cosBox a.arithmetic)

def checkLocalWitness (w : FastWitness) : Bool :=
  decide (CellCheck candidateScale (meshV w.row.k) (meshV (w.row.k+1))
    (exactScaled w.row.lowerJ) (exactScaled w.row.upperJ) (exactScaled w.row.upperQ) w.cell) &&
  decide (FastInequalities w)

theorem checkLocalWitness_sound {w : FastWitness}
    (ha : checkCachedEndpoint w.left = true)
    (hb : checkCachedEndpoint w.right = true)
    (hc : checkLocalWitness w = true) : checkRow w.row = true := by
  have ha' := Bool.and_eq_true_iff.mp ha
  have hb' := Bool.and_eq_true_iff.mp hb
  have hc' := Bool.and_eq_true_iff.mp hc
  apply checkFastWitness_sound (w := w)
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ha'.1,hb'.1⟩,ha'.2⟩,hb'.2⟩,
      hc'.1⟩,hc'.2⟩

theorem checkRows_cons {r : Row} {rs : List Row}
    (hr : checkRow r = true) (hs : checkRows rs = true) : checkRows (r::rs) = true :=
  Bool.and_eq_true_iff.mpr ⟨hr,hs⟩

end TwinBrunSieve.Certificate47
