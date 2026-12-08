import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace GoldbachPrefix

def tag (K q : ℕ) : ℕ := if q ≤ K then (if q.Prime then 1 else 0) else q

def mult (K a bits : ℕ) : ℕ → ℕ
  | 0 => if bits = 0 then 1 else 0
  | f+1 => if bits = 0 then 1 else
    tag K (2*(a+bits.log2)+1) * mult K a (bits ^^^ (2^bits.log2)) f

theorem tag_of_bit {K a bits P i fuel : ℕ} (hP : P ≠ 1)
    (hc : (mult K a bits fuel).Coprime P) (hi : bits.testBit i = true) :
    (tag K (2*(a+i)+1)).Coprime P := by
  induction fuel generalizing bits with
  | zero =>
    have hn : bits ≠ 0 := by rintro rfl; simp only [Nat.zero_testBit] at hi; contradiction
    simp only [mult,if_neg hn,Nat.coprime_zero_left] at hc
    contradiction
  | succ f ih =>
    have hn : bits ≠ 0 := by rintro rfl; simp only [Nat.zero_testBit] at hi; contradiction
    rw [mult, if_neg hn, Nat.coprime_mul_iff_left] at hc
    by_cases he : bits.log2 = i
    · subst i; exact hc.1
    · apply ih hc.2
      simp only [Nat.testBit_xor, Nat.testBit_two_pow_of_ne he, hi]
      rfl

theorem prime_of_tag {K q P B : ℕ} (hP : P ≠ 1) (hK : 2 ≤ K)
    (hcover : ∀ d, d.Prime → d ≤ K → d ∣ P)
    (hB : B.sqrt ≤ K) (hq : q ≤ B) (h : (tag K q).Coprime P) : q.Prime := by
  by_cases hk : q ≤ K
  · by_contra hn
    simp only [tag,if_pos hk,if_neg hn,Nat.coprime_zero_left] at h
    contradiction
  · simp only [tag, if_neg hk] at h
    apply Nat.prime_def_le_sqrt.mpr
    constructor
    · omega
    · intro d hd hs hdiv
      have hp := Nat.minFac_prime (show d ≠ 1 by omega)
      have hpd := Nat.minFac_dvd d
      have hb := (Nat.sqrt_le_sqrt hq).trans hB
      have hsmall := (Nat.minFac_le (by omega : 0 < d)).trans (hs.trans hb)
      have he := Nat.eq_one_of_dvd_coprimes h (hpd.trans hdiv) (hcover _ hp hsmall)
      exact hp.ne_one he

theorem coprime_of_residue {z v P : ℕ} (h : (z*v)%P = 1) : z.Coprime P := by
  change z.gcd P = 1
  apply Nat.dvd_one.mp
  rw [← h]
  exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right z P)).mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left z P) v)

end GoldbachPrefix
namespace GoldbachPrefix

def PrimeMask (a bits : ℕ) : Prop := ∀ i, bits.testBit i = true → (2*(a+i)+1).Prime

theorem mask_piece {a bits fuel P K len : ℕ} (hP : P ≠ 1) (hK : 2 ≤ K)
    (hcover : ∀ d, d.Prime → d ≤ K → d ∣ P)
    (hB : (2*(a+len)+1).sqrt ≤ K) (hb : bits < 2^len)
    (hc : (mult K a bits fuel).Coprime P) : PrimeMask a bits := by
  intro i hi
  have hil : i < len := by
    by_contra! hh
    have he := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) hh))
    exact Bool.noConfusion (hi.symm.trans he)
  exact prime_of_tag hP hK hcover hB (by omega) (tag_of_bit hP hc hi)

theorem mask_merge {a off x y : ℕ} (hx : PrimeMask a x) (hy : PrimeMask (a+off) y) :
    PrimeMask a (x ||| (y <<< off)) := by
  intro i hi
  simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hi
  rcases hi with hh | ⟨ho,hh⟩
  · exact hx i hh
  · have he := hy _ hh
    convert he using 1 <;> omega

def pcover (P a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (decide (P%a = 0) || !(decide a.Prime)) && pcover P (a+1) k

theorem pcover_sound {P a k : ℕ} (h : pcover P a k = true) :
    ∀ d, a ≤ d → d < a+k → d.Prime → d ∣ P := by
  induction k generalizing a with
  | zero => intro d h1 h2; omega
  | succ k ih =>
    intro d h1 h2 hp
    simp only [pcover,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      Bool.not_eq_true',decide_eq_false_iff_not] at h
    by_cases he : d=a
    · subst d
      exact Nat.dvd_of_mod_eq_zero (h.1.resolve_right (not_not_intro hp))
    · exact ih h.2 d (by omega) (by omega) hp

end GoldbachPrefix

open Classical

namespace SharpBounds

/-- Goldbach Comet Multiplicity Floor: Every Even 2m ∈ [200, 1000] Has ≥ C Prime Partitions (`min_{100 <= m <= 500} |{p <= m prime : 2m - p is prime}| >= C  (sharp minimum 6 at 2m = 212)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ m : ℕ, 100 ≤ m ∧ m ≤ 500 → C ≤ ((((Finset.Icc 2 m).filter (fun p => Nat.Prime p ∧ Nat.Prime (2 * m - p))).card : ℕ) : ℝ)

private def bitP : ℕ := 200560490130
private def primeBits : ℕ := 0x48928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e

private theorem validBits : GoldbachPrefix.PrimeMask 0 primeBits := by
  apply GoldbachPrefix.mask_piece (K := 31) (P := bitP) (fuel := 167) (len := 501) (by decide) (by decide)
  · intro d hp hd
    exact GoldbachPrefix.pcover_sound (a:=0) (k:=32) (by decide +kernel) d (by omega) (by omega) hp
  · apply Nat.le_of_lt_succ; apply Nat.sqrt_lt.mpr; decide
  · decide +kernel
  · exact GoldbachPrefix.coprime_of_residue (v:=188961144023) (by decide +kernel)

private def primeBit (n : ℕ) : Bool := decide (n=2) || (decide (n%2=1) && primeBits.testBit (n/2))

private theorem bit_prime {n : ℕ} (h : primeBit n = true) : n.Prime := by
  simp only [primeBit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with he | ⟨ho,hh⟩
  · exact he ▸ Nat.prime_two
  · have hp := validBits (n/2) hh
    rwa [show 2*(0+n/2)+1 = n by omega] at hp

private def unpack (code : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => code % 256 :: unpack (code / 256) k

private def good (m code : ℕ) : Bool :=
  let l := unpack code 6
  decide l.Nodup && l.all (fun p => decide (2 ≤ p ∧ p ≤ m) && (primeBit p && primeBit (2*m-p)))

private theorem unpack_length (code k : ℕ) : (unpack code k).length = k := by
  induction k generalizing code with
  | zero => rfl
  | succ k ih => simp only [unpack,List.length_cons,ih]

private theorem six (m code : ℕ) (h : good m code = true) :
    6 ≤ ((Finset.Icc 2 m).filter (fun p => p.Prime ∧ (2*m-p).Prime)).card := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  calc
    6 = ((unpack code 6).toFinset).card := by rw [List.toFinset_card_of_nodup h.1,unpack_length]
    _ ≤ _ := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨⟨hl,hu⟩,hp,hq⟩ := h.2 p (List.mem_toFinset.mp hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu⟩,bit_prime hp,bit_prime hq⟩

private def allSix (m code : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => good m (code % (2^48)) && allSix (m+1) (code / (2^48)) k

private theorem spanSix (m code k : ℕ) (h : allSix m code k = true) :
    ∀ t, m ≤ t → t < m+k → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := by
  induction k generalizing m code with
  | zero => intro t ht hl; omega
  | succ k ih =>
    rw [allSix,Bool.and_eq_true] at h
    intro t ht hl
    by_cases e : t=m
    · subst t; exact six m _ h.1
    · exact ih _ _ h.2 t (by omega) (by omega)

private theorem block100 : ∀ t, 100 ≤ t → t < 116 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 100 0x43251f1307032f251f1d1105593b352f1d0349433d2b1f0d2b291f1d170b47352f291d174f433d2513072b2517131105532f2917110367493d1f130d1f1d13110d0b473b291d110b614f432b0d071f170d0b0705351d170b05033d2b25130703 16 (by decide +kernel)

private theorem block116 : ∀ t, 116 ≤ t → t < 132 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 116 0x53471d170b05433d251f13032f1f1d131107533b1d171105493d2b1f0d03291d17130d0b473b3517110b6d61432513071713110d0705352f110b05033d2b1f130d03291d110d0b07473b2f290b05492b250d07032925170b0705533b35290503 16 (by decide +kernel)

private theorem block132 : ∀ t, 132 ≤ t → t < 148 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 132 0x251f17110d0b3b35291d170b4f433d130d071f13110b07052f1d17110503493d2b0d0703291f130d0b05291d17110b037f614f4325072b25130d07052917110b05034f493d2b1f03251f1d130d0747291d110b056749432b250329251f170d07 16 (by decide +kernel)

private theorem block148 : ∀ t, 148 ≤ t → t < 164 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 148 0x7f67612b130d291f110d0b073b35291d0b054f2b250d07032f29250b07053b352f170503492b251f07032b291f1d1305352f291d11036d614f43251f432b251d170d47352f29170b674f493d1f131f1d171311073b2f291d1105614943130d03 16 (by decide +kernel)

private theorem block164 : ∀ t, 164 ≤ t → t < 180 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 164 0x65592f290b054f492b13070329251711070553473b290503432b25130d034329251f110b716b5953351d433d251f0d073d3b1f1d0b05473b2f1d17036d61433d1f07352b1d171305473529171103978b6d673d132f251713110d59473b2f110b 16 (by decide +kernel)

private theorem block180 : ∀ t, 180 ≤ t → t < 196 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 180 0x251f17110b07836b47291d054925130d07032f251f110b056559471d170349432b1f0d07291f1d130b05533b1d17110361433d2b25073b2917130d053b3517110b037f613d251f13351d13110d0747352f110b05978b4f1f0d032b1d170d0b07 16 (by decide +kernel)

private theorem block196 : ∀ t, 196 ≤ t → t < 212 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 196 0x8b6d492b0d0329251f17130b6b65473b1d114f432b2513072f291f110d053b351d170b03493d2b251f0d3b291d130b073b352f1711054943251f07032b1d17130d05352f29110b039d7f433d1f13251d17110d0765532f290b054f3d2b130d03 16 (by decide +kernel)

private theorem block212 : ∀ t, 212 ≤ t → t < 228 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 212 0x654735170b05492b1f130d031f1d13110b07593b2f1d11054943250d07032f2b170d0b053b3529170b03433d2b1f1307251d1311070553352f11050361433d250d03352b1f170d0b53472f291d0b614f3d1f13072b251d1107056b4729170503 16 (by decide +kernel)

private theorem block228 : ∀ t, 228 ≤ t → t < 244 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 228 0x2b251d17130753352917110567493d2b1303251f1713110d593b2f1d110b4f432b25130d291f110d0b0735291d170b053d251f0d0703251d130b0705532f1711050361432b1f07031f1d17130d053b291d110b037f6d4f3d25132f2517110d07 16 (by decide +kernel)

private theorem block244 : ∀ t, 244 ≤ t → t < 260 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 244 0x6d614f3d1f1335251d110d0747352f170b058b674f490d032b1f17130b073b2f291d110549432b1307032b2925110d053b3529170b034f433d2b250d29251f130b076b352f1d1105493d251f0703352b1f1d0d052f291d170b03978b6d4f431f 16 (by decide +kernel)

private theorem block260 : ∀ t, 260 ≤ t → t < 276 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 260 0x473b2f291d03978b7f6d3d073b2f2b251705655335291703a36d674f2b133529251f131159473b2f1d1167614f49250d432f2b1f0d0b4735291d170b6149432b1f0729251d1307053b2f171105037f67433d25033b2b1f17130d3b35291d110b 16 (by decide +kernel)

private theorem block276 : ∀ t, 276 ≤ t → t < 292 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 276 0x3b29130d0b05473b17110b039d8b4f251f07351d130d07054735110b0503978b6d491f033d2f1d170d0765593b2f0b05674f432b13033d2b2917110753473b352905493d25130d0347433b25110b89716b59352f9d61431f0d07352b1f1d0b05 16 (by decide +kernel)

private theorem block292 : ∀ t, 292 ≤ t → t < 308 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 292 0x49432b250d072b29130d0b052f2917110b036d433d251f07251d130d07052f29110b05038b674f3d1f03251f1d170d076b59291d0b058b6d614913032f251f1711075953471d170567432b130d032f291f13110b896b531d1711613d2b250d07 16 (by decide +kernel)

private theorem block308 : ∀ t, 308 ≤ t → t < 324 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 308 0x3b352f1d0503432b251f0d03472b291d170b5347352f2917433d251f1307251d1713110571472f291103c16d3d1f130d1f1d17110d0b6b473b291d0b7f674f130d071f17110b07053b351d170503492b130d0703291f13110b05352f1d171103 16 (by decide +kernel)

private theorem block324 : ∀ t, 324 ≤ t → t < 340 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 324 0x2f251f131105533b1d17110349433d2b1f0d291f1d130d0b47351d17110b7f61433d25072f17130d07052f17110b05038b3d2b1f1303291d13110d07473b29110b056d4f2b250d032925170d0b0759533b350b052b251f130703291f1d110705 16 (by decide +kernel)

private theorem block340 : ∀ t, 340 ≤ t → t < 356 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 340 0x67614f432513433d2f1f11073b352f1d1705493d2b1f0d033b2b291d130b3b352f2917117f614f4325072b2517130d05352f29110b03974f493d1f13251f1d110d07472f291d0b054f49432b0d0329251f170b075953291d1705433d25130703 16 (by decide +kernel)

private theorem block356 : ∀ t, 356 ≤ t → t < 372 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 356 0x59533b291703614f431f0d072f251d130b0559533b3511037f67493d2b073b291f170d0547352f1d0b037f6d614325134943352b110753472f291705674f3d1f0d032f2b251d130b8365473b29116d6761492b0729251f170d05473b351d0b03 16 (by decide +kernel)

private theorem block372 : ∀ t, 372 ≤ t → t < 388 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 372 0x291f17110d055947351d0b033d2b251f130d3b291d110b076b59532f170549251f0d07032b1d17130b0565533b2911037f61431f1307251d17110d056b6547350b036d4f3d2b130d291f17110b076559472f1d054925130d07033d352b110b05 16 (by decide +kernel)

private theorem block388 : ∀ t, 388 ≤ t → t < 404 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 388 0x614f49432513352f2b1f110765533b291d05433d2b1f0d033b2f29251d0bb3958971351767433d2b250735291f17130559472f1d1103614f3d251f13352f2b1d110d6b655329170b8b6d492b1f0d251d17130b078983653b1105432b25130703 16 (by decide +kernel)

private theorem block404 : ∀ t, 404 ≤ t → t < 420 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 404 0xb389291d110b67614f430d0725170d0b0705473b170b0503493d2b130703291f1311070553351d110503614943250d034f473d350d0b89653b2f170b6d4f433d1f072f2b1d130705473529110503674f493d2b033b352925170d95836b592f0b 16 (by decide +kernel)

private theorem block420 : ∀ t, 420 ≤ t → t < 436 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 420 0x291f110d0b073b2f291d0b054f2b250d07032b29250b07055935291705036749251f07032f251f1d1305533b2f1d11037f6761432b1f2b291f1d170d5935291d170b6d614f3d25133b251713110753472f17110567491f130d031f1d13110d0b 16 (by decide +kernel)

private theorem block436 : ∀ t, 436 ≤ t → t < 452 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 436 0xa3974f492b1329251713110d59473b29110b49432b25130d251f110d0b075347351d0b053d251f0d07033b1f1d0b07053b2f1d17050361493d1f0703352b1d1713053b3529171103978b7f6d43132f251713110d7165352f110b8b673d2b130d 16 (by decide +kernel)

private theorem block452 : ∀ t, 452 ≤ t → t < 468 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 452 0x6b47352f17056d674f490d03352f2b17130b6559472f29116149432b13072b2925110d0565533b290b0361433d2b250d3b29251f0b076b593b351d05673d251f0703493b351f1d0547352f1d17039d978b614f1f352f2b1d17136b532f291711 16 (by decide +kernel)

private theorem block468 : ∀ t, 468 ≤ t → t < 484 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 468 0x3b2f251d130d65533517110b978b6d674f2b291f17130d07472f1d110b05614f49251303432f2b110d07594729170b0549432b1f0d0329251d130b076b59533b11059d433d2507033d3b1f170d05533b351d0b037f6d4f3d1f13493b351d1107 16 (by decide +kernel)

private theorem block484 : ∀ t, 484 ≤ t → t < 500 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 484 0xd38b4f3d1f073b2b1d130d052f2917110b03dfb5a38b6d492b2517130d073b2f29110b056d674f4313032b251f110d074735291d0b0561493d2b0d033b29251f0b0771592f1d17059761432507033d352b1f13053b291d171103b59d8b6d3d1f 16 (by decide +kernel)

private theorem block500 : ∀ t, 500 ≤ t → t < 501 → 6 ≤ ((Finset.Icc 2 t).filter (fun p => p.Prime ∧ (2*t-p).Prime)).card := spanSix 500 0x352f1d171103 1 (by decide +kernel)

theorem target_bound : target_pred (6) := by
  intro m hm
  suffices h : 6 ≤ ((Finset.Icc 2 m).filter (fun p => Nat.Prime p ∧ Nat.Prime (2*m-p))).card by exact_mod_cast h
  by_cases hb308 : m < 308
  · by_cases hb196 : m < 196
    · by_cases hb148 : m < 148
      · by_cases hb116 : m < 116
        · exact block100 m (by omega) (by omega)
        · by_cases hb132 : m < 132
          · exact block116 m (by omega) (by omega)
          · exact block132 m (by omega) (by omega)
      · by_cases hb164 : m < 164
        · exact block148 m (by omega) (by omega)
        · by_cases hb180 : m < 180
          · exact block164 m (by omega) (by omega)
          · exact block180 m (by omega) (by omega)
    · by_cases hb244 : m < 244
      · by_cases hb212 : m < 212
        · exact block196 m (by omega) (by omega)
        · by_cases hb228 : m < 228
          · exact block212 m (by omega) (by omega)
          · exact block228 m (by omega) (by omega)
      · by_cases hb276 : m < 276
        · by_cases hb260 : m < 260
          · exact block244 m (by omega) (by omega)
          · exact block260 m (by omega) (by omega)
        · by_cases hb292 : m < 292
          · exact block276 m (by omega) (by omega)
          · exact block292 m (by omega) (by omega)
  · by_cases hb404 : m < 404
    · by_cases hb356 : m < 356
      · by_cases hb324 : m < 324
        · exact block308 m (by omega) (by omega)
        · by_cases hb340 : m < 340
          · exact block324 m (by omega) (by omega)
          · exact block340 m (by omega) (by omega)
      · by_cases hb372 : m < 372
        · exact block356 m (by omega) (by omega)
        · by_cases hb388 : m < 388
          · exact block372 m (by omega) (by omega)
          · exact block388 m (by omega) (by omega)
    · by_cases hb452 : m < 452
      · by_cases hb420 : m < 420
        · exact block404 m (by omega) (by omega)
        · by_cases hb436 : m < 436
          · exact block420 m (by omega) (by omega)
          · exact block436 m (by omega) (by omega)
      · by_cases hb484 : m < 484
        · by_cases hb468 : m < 468
          · exact block452 m (by omega) (by omega)
          · exact block468 m (by omega) (by omega)
        · by_cases hb500 : m < 500
          · exact block484 m (by omega) (by omega)
          · exact block500 m (by omega) (by omega)

set_option profiler true in
theorem minimum_attained : ((Finset.Icc 2 106).filter (fun p => Nat.Prime p ∧ Nat.Prime (212-p))).card = 6 := by decide +kernel

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
