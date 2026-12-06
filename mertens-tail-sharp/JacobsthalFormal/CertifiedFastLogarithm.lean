import JacobsthalFormal.LogarithmCertificate
namespace JacobsthalFormal
open JacobsthalLean
def certifiedLogTwoData : LogSeriesCertificate := ⟨⟨2000000000000000000,2000000000000000000⟩,⟨333333333333333333,333333333333333334⟩,[(⟨37037037037037036,37037037037037038⟩,⟨345679012345679011,345679012345679014⟩), (⟨4115226337448559,4115226337448560⟩,⟨346502057613168722,346502057613168726⟩), (⟨457247370827617,457247370827618⟩,⟨346567378666144095,346567378666144100⟩), (⟨50805263425290,50805263425291⟩,⟨346573023695413571,346573023695413577⟩), (⟨5645029269476,5645029269477⟩,⟨346573536879892614,346573536879892621⟩), (⟨627225474386,627225474387⟩,⟨346573585128006028,346573585128006036⟩), (⟨69691719376,69691719377⟩,⟨346573589774120653,346573589774120662⟩), (⟨7743524375,7743524376⟩,⟨346573590229622086,346573590229622096⟩), (⟨860391597,860391598⟩,⟨346573590274905854,346573590274905865⟩)],⟨693147180549811708,693147181549811730⟩,0⟩
def certifiedLogTwo : NIV := ⟨693147180549811708,693147181549811730⟩
theorem certifiedLogTwo_checked : certifiedLogOneTwo certifiedLogTwoData=some certifiedLogTwo := by decide +kernel
theorem certifiedLogTwo_sound : Encloses certifiedLogTwo (Real.log 2) :=
  certifiedLogOneTwo_sound (by simpa [certifiedLogTwoData, NIV.ofNat, ivScale] using encloses_ofNat 2) certifiedLogTwo_checked
def certifiedFastLogNat (p : ℕ) (c : LogSeriesCertificate) : Option NIV := do
  if optionNivEqual (NIV.frac p (2^c.shift)) c.arg=false then none else do
  let l ← certifiedLogOneTwo c
  let out := NIV.add (NIV.mul (NIV.ofNat c.shift) certifiedLogTwo) l
  if nivEqual out c.value then some c.value else none

theorem certifiedFastLogNat_sound {p : ℕ} {c : LogSeriesCertificate} {out : NIV}
    (hp : 0<p) (he : certifiedFastLogNat p c=some out) : Encloses out (Real.log p) := by
  unfold certifiedFastLogNat at he
  split at he
  next h => contradiction
  next h =>
    have ha : NIV.frac p (2^c.shift)=some c.arg := by
      apply optionNivEqual_sound
      cases hh : optionNivEqual (NIV.frac p (2^c.shift)) c.arg <;> simp_all
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at he
    obtain ⟨l,hl,ho⟩ := he
    split at ho
    next hv =>
      have heqv := nivEqual_sound hv
      cases Option.some.inj ho
      have hla := certifiedLogOneTwo_sound (encloses_frac ha) hl
      have h := encloses_add (encloses_mul (encloses_ofNat c.shift) certifiedLogTwo_sound) hla
      have hpR : (0:ℝ)<p := by exact_mod_cast hp
      have heq : (c.shift:ℝ)*Real.log 2+Real.log ((p:ℝ)/(2^c.shift:ℕ))=Real.log p := by
        push_cast
        rw [Real.log_div hpR.ne' (by positivity),Real.log_pow]
        ring
      rw [heq,heqv] at h
      exact h
    next hbad => contradiction
end JacobsthalFormal
