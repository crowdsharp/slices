import Pass100.Wheel

namespace Subcubic.Pass100

structure Wheel where
  modulus : ℕ
  density : ℚ
  error : ℚ
  bound : WheelBound modulus density error
  density_nonneg : 0 ≤ density
  error_nonneg : 0 ≤ error

def base : Wheel := ⟨210,(8/35),(106/35),wheel210,by decide +kernel,by decide +kernel⟩

def wheel2310 : Wheel where
  modulus := 2310
  density := (16/77)
  error := (212/35)
  bound := by
    have h := base.bound.extend (q := 11) (by decide) (by decide) (by decide)
    convert h using 1 <;> decide +kernel
  density_nonneg := by decide +kernel
  error_nonneg := by decide +kernel

def wheel30030 : Wheel where
  modulus := 30030
  density := (192/1001)
  error := (424/35)
  bound := by
    have h := wheel2310.bound.extend (q := 13) (by decide) (by decide) (by decide)
    convert h using 1 <;> decide +kernel
  density_nonneg := by decide +kernel
  error_nonneg := by decide +kernel

def wheel510510 : Wheel where
  modulus := 510510
  density := (3072/17017)
  error := (848/35)
  bound := by
    have h := wheel30030.bound.extend (q := 17) (by decide) (by decide) (by decide)
    convert h using 1 <;> decide +kernel
  density_nonneg := by decide +kernel
  error_nonneg := by decide +kernel

def wheel9699690 : Wheel where
  modulus := 9699690
  density := (55296/323323)
  error := (1696/35)
  bound := by
    have h := wheel510510.bound.extend (q := 19) (by decide) (by decide) (by decide)
    convert h using 1 <;> decide +kernel
  density_nonneg := by decide +kernel
  error_nonneg := by decide +kernel

def wheel223092870 : Wheel where
  modulus := 223092870
  density := (110592/676039)
  error := (3392/35)
  bound := by
    have h := wheel9699690.bound.extend (q := 23) (by decide) (by decide) (by decide)
    convert h using 1 <;> decide +kernel
  density_nonneg := by decide +kernel
  error_nonneg := by decide +kernel

def wheel6469693230 : Wheel where
  modulus := 6469693230
  density := (442368/2800733)
  error := (6784/35)
  bound := by
    have h := wheel223092870.bound.extend (q := 29) (by decide) (by decide) (by decide)
    convert h using 1 <;> decide +kernel
  density_nonneg := by decide +kernel
  error_nonneg := by decide +kernel

def wheel200560490130 : Wheel where
  modulus := 200560490130
  density := (13271040/86822723)
  error := (13568/35)
  bound := by
    have h := wheel6469693230.bound.extend (q := 31) (by decide) (by decide) (by decide)
    convert h using 1 <;> decide +kernel
  density_nonneg := by decide +kernel
  error_nonneg := by decide +kernel

def wheel7420738134810 : Wheel where
  modulus := 7420738134810
  density := (477757440/3212440751)
  error := (27136/35)
  bound := by
    have h := wheel200560490130.bound.extend (q := 37) (by decide) (by decide) (by decide)
    convert h using 1 <;> decide +kernel
  density_nonneg := by decide +kernel
  error_nonneg := by decide +kernel

def family : ℕ → Wheel
  | 0 => base
  | 1 => wheel2310
  | 2 => wheel30030
  | 3 => wheel510510
  | 4 => wheel9699690
  | 5 => wheel223092870
  | 6 => wheel6469693230
  | 7 => wheel200560490130
  | 8 => wheel7420738134810
  | _ => base

end Subcubic.Pass100
