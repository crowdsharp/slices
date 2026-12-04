import BrunTitchmarsh.PrimeLogPrefixEval47
import BrunTitchmarsh.CoprimePrimeList
import BrunTitchmarsh.SelbergEta
import JacobsthalFormal.FastSharpLogV226

namespace BrunTitchmarsh
open JacobsthalLean JacobsthalFormal Finset
set_option Elab.async false
set_option maxHeartbeats 0

noncomputable def primeLogTerm47 (p : ℕ) : ℝ := Real.log p/((p : ℝ)*((p : ℝ)-1))

theorem primeLogListTerm47_sound {p : ℕ} (hp : 1 ≤ p) {v : NIV}
    (h : primeLogListTerm47 p = some v) : Encloses v (primeLogTerm47 p) := by
  unfold primeLogListTerm47 at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some'] at h
  obtain ⟨lp, hlp, hv⟩ := h
  have hv' := encloses_div (encloses_sharpLogPosNat hlp)
    (encloses_ofNat (p*(p-1))) hv
  simpa [primeLogTerm47, Nat.cast_sub hp] using hv'

theorem primeLogListEval47_sound {ps : List ℕ} {acc out : NIV} {a : ℝ}
    (ha : Encloses acc a) (hp : ∀ p ∈ ps, 1 ≤ p)
    (h : primeLogListEval47 ps acc = some out) :
    Encloses out (a+(ps.map primeLogTerm47).sum) := by
  induction ps generalizing acc a with
  | nil =>
    simp only [primeLogListEval47, Option.some.injEq] at h
    subst out
    simpa using ha
  | cons p ps ih =>
    simp only [primeLogListEval47, Option.bind_eq_bind, Option.bind_eq_some'] at h
    obtain ⟨v,hv,ho⟩ := h
    have hrec := ih (encloses_add ha (primeLogListTerm47_sound (hp p (by simp)) hv))
      (fun q hq => hp q (by simp [hq])) ho
    simpa [List.map_cons, List.sum_cons, add_assoc] using hrec

theorem primeLogListSum47_eq_prefix {M : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers 1 M ps) (hn : ps.Nodup) :
    (ps.map primeLogTerm47).sum = primePowerCorrection M := by
  have he : ps.toFinset = (range (M+1)).filter Nat.Prime := by
    ext p
    constructor
    · intro h
      have ht := (hc p).mp (List.mem_toFinset.mp h)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),ht.1⟩
    · intro h
      obtain ⟨hr,hp⟩ := mem_filter.mp h
      have hn := mem_range.mp hr
      exact List.mem_toFinset.mpr ((hc p).mpr ⟨hp,by omega,Nat.coprime_one_right p⟩)
  rw [← List.sum_toFinset _ hn, he]
  rfl

theorem primeLogList47_checked_sound {ps : List ℕ} {v : NIV}
    (hp : ∀ p ∈ ps, 1 ≤ p)
    (hc : primeLogListEval47 ps (NIV.ofNat 0) = some v) :
    Encloses v (ps.map primeLogTerm47).sum := by
  simpa only [zero_add] using primeLogListEval47_sound (a := 0) (by simpa using encloses_ofNat 0) hp hc

theorem primeLogSum47_append {ps qs : List ℕ} {a b : NIV}
    (hp : Encloses a (ps.map primeLogTerm47).sum)
    (hq : Encloses b (qs.map primeLogTerm47).sum) :
    Encloses (NIV.add a b) ((ps++qs).map primeLogTerm47).sum := by
  simpa using encloses_add hp hq

end BrunTitchmarsh
