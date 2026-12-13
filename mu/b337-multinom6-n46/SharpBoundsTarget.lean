import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mu/b337-multinom6-n46/ (exclude .lake/) -/


namespace SharpBounds

/-- Central 6-Multinomial (6·46)!/(46!)^6 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (6 * 46)) : ℝ) / (((Nat.factorial 46) : ℝ) ^ 6))

set_option maxRecDepth 2000

theorem target_bound : target_pred (100435464079052952018539220259347866669207832726437094926172479788828454538500568380719965073946352769062569472409698544729721963086337869442341757375493829780039372804483989734363979150718417795146547200000000) := by
  unfold target_pred
  have hnum : Nat.factorial (6 * 46) = 2788080104957639191680903001314480365358208808594579728293284812921096767321237014975648559809402832080216720845635210496880141845495936417355321351495199230301718310340364607456251452629551945091569444362117400247244754510080815710039408642004413313259312731475441990221075975772090870168192957569821358384057572518460332424123112546009218539458350498795914485125737116013596593452093236702874134234197830946061763324118761731635414950062979415154163942499193567649728095700240303338291200000000000000000000000000000000000000000000000000000000000000000000 := rfl
  have hden : Nat.factorial 46 = 5502622159812088949850305428800254892961651752960000000000 := rfl
  rw [hnum, hden]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
