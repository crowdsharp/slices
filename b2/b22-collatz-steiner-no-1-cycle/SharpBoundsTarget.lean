import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.NormNum.Prime
/- Eric Merle, One Obstruction, Three Faces, https://doi.org/10.5281/zenodo.23498095 (CC BY 4.0). Source: https://github.com/ericmerle3789/one-obstruction-three-faces-lean, module Logs23.TwoLog. Adapted as a single file; module scopes and private names adjusted.
Attribution 4.0 International

=======================================================================

Creative Commons Corporation ("Creative Commons") is not a law firm and
does not provide legal services or legal advice. Distribution of
Creative Commons public licenses does not create a lawyer-client or
other relationship. Creative Commons makes its licenses and related
information available on an "as-is" basis. Creative Commons gives no
warranties regarding its licenses, any material licensed under their
terms and conditions, or any related information. Creative Commons
disclaims all liability for damages resulting from their use to the
fullest extent possible.

Using Creative Commons Public Licenses

Creative Commons public licenses provide a standard set of terms and
conditions that creators and other rights holders may use to share
original works of authorship and other material subject to copyright
and certain other rights specified in the public license below. The
following considerations are for informational purposes only, are not
exhaustive, and do not form part of our licenses.

     Considerations for licensors: Our public licenses are
     intended for use by those authorized to give the public
     permission to use material in ways otherwise restricted by
     copyright and certain other rights. Our licenses are
     irrevocable. Licensors should read and understand the terms
     and conditions of the license they choose before applying it.
     Licensors should also secure all rights necessary before
     applying our licenses so that the public can reuse the
     material as expected. Licensors should clearly mark any
     material not subject to the license. This includes other CC-
     licensed material, or material used under an exception or
     limitation to copyright. More considerations for licensors:
    wiki.creativecommons.org/Considerations_for_licensors

     Considerations for the public: By using one of our public
     licenses, a licensor grants the public permission to use the
     licensed material under specified terms and conditions. If
     the licensor's permission is not necessary for any reason--for
     example, because of any applicable exception or limitation to
     copyright--then that use is not regulated by the license. Our
     licenses grant only permissions under copyright and certain
     other rights that a licensor has authority to grant. Use of
     the licensed material may still be restricted for other
     reasons, including because others have copyright or other
     rights in the material. A licensor may make special requests,
     such as asking that all changes be marked or described.
     Although not required by our licenses, you are encouraged to
     respect those requests where reasonable. More considerations
     for the public:
    wiki.creativecommons.org/Considerations_for_licensees

=======================================================================

Creative Commons Attribution 4.0 International Public License

By exercising the Licensed Rights (defined below), You accept and agree
to be bound by the terms and conditions of this Creative Commons
Attribution 4.0 International Public License ("Public License"). To the
extent this Public License may be interpreted as a contract, You are
granted the Licensed Rights in consideration of Your acceptance of
these terms and conditions, and the Licensor grants You such rights in
consideration of benefits the Licensor receives from making the
Licensed Material available under these terms and conditions.


Section 1 -- Definitions.

  a. Adapted Material means material subject to Copyright and Similar
     Rights that is derived from or based upon the Licensed Material
     and in which the Licensed Material is translated, altered,
     arranged, transformed, or otherwise modified in a manner requiring
     permission under the Copyright and Similar Rights held by the
     Licensor. For purposes of this Public License, where the Licensed
     Material is a musical work, performance, or sound recording,
     Adapted Material is always produced where the Licensed Material is
     synched in timed relation with a moving image.

  b. Adapter's License means the license You apply to Your Copyright
     and Similar Rights in Your contributions to Adapted Material in
     accordance with the terms and conditions of this Public License.

  c. Copyright and Similar Rights means copyright and/or similar rights
     closely related to copyright including, without limitation,
     performance, broadcast, sound recording, and Sui Generis Database
     Rights, without regard to how the rights are labeled or
     categorized. For purposes of this Public License, the rights
     specified in Section 2(b)(1)-(2) are not Copyright and Similar
     Rights.

  d. Effective Technological Measures means those measures that, in the
     absence of proper authority, may not be circumvented under laws
     fulfilling obligations under Article 11 of the WIPO Copyright
     Treaty adopted on December 20, 1996, and/or similar international
     agreements.

  e. Exceptions and Limitations means fair use, fair dealing, and/or
     any other exception or limitation to Copyright and Similar Rights
     that applies to Your use of the Licensed Material.

  f. Licensed Material means the artistic or literary work, database,
     or other material to which the Licensor applied this Public
     License.

  g. Licensed Rights means the rights granted to You subject to the
     terms and conditions of this Public License, which are limited to
     all Copyright and Similar Rights that apply to Your use of the
     Licensed Material and that the Licensor has authority to license.

  h. Licensor means the individual(s) or entity(ies) granting rights
     under this Public License.

  i. Share means to provide material to the public by any means or
     process that requires permission under the Licensed Rights, such
     as reproduction, public display, public performance, distribution,
     dissemination, communication, or importation, and to make material
     available to the public including in ways that members of the
     public may access the material from a place and at a time
     individually chosen by them.

  j. Sui Generis Database Rights means rights other than copyright
     resulting from Directive 96/9/EC of the European Parliament and of
     the Council of 11 March 1996 on the legal protection of databases,
     as amended and/or succeeded, as well as other essentially
     equivalent rights anywhere in the world.

  k. You means the individual or entity exercising the Licensed Rights
     under this Public License. Your has a corresponding meaning.


Section 2 -- Scope.

  a. License grant.

       1. Subject to the terms and conditions of this Public License,
          the Licensor hereby grants You a worldwide, royalty-free,
          non-sublicensable, non-exclusive, irrevocable license to
          exercise the Licensed Rights in the Licensed Material to:

            a. reproduce and Share the Licensed Material, in whole or
               in part; and

            b. produce, reproduce, and Share Adapted Material.

       2. Exceptions and Limitations. For the avoidance of doubt, where
          Exceptions and Limitations apply to Your use, this Public
          License does not apply, and You do not need to comply with
          its terms and conditions.

       3. Term. The term of this Public License is specified in Section
          6(a).

       4. Media and formats; technical modifications allowed. The
          Licensor authorizes You to exercise the Licensed Rights in
          all media and formats whether now known or hereafter created,
          and to make technical modifications necessary to do so. The
          Licensor waives and/or agrees not to assert any right or
          authority to forbid You from making technical modifications
          necessary to exercise the Licensed Rights, including
          technical modifications necessary to circumvent Effective
          Technological Measures. For purposes of this Public License,
          simply making modifications authorized by this Section 2(a)
          (4) never produces Adapted Material.

       5. Downstream recipients.

            a. Offer from the Licensor -- Licensed Material. Every
               recipient of the Licensed Material automatically
               receives an offer from the Licensor to exercise the
               Licensed Rights under the terms and conditions of this
               Public License.

            b. No downstream restrictions. You may not offer or impose
               any additional or different terms or conditions on, or
               apply any Effective Technological Measures to, the
               Licensed Material if doing so restricts exercise of the
               Licensed Rights by any recipient of the Licensed
               Material.

       6. No endorsement. Nothing in this Public License constitutes or
          may be construed as permission to assert or imply that You
          are, or that Your use of the Licensed Material is, connected
          with, or sponsored, endorsed, or granted official status by,
          the Licensor or others designated to receive attribution as
          provided in Section 3(a)(1)(A)(i).

  b. Other rights.

       1. Moral rights, such as the right of integrity, are not
          licensed under this Public License, nor are publicity,
          privacy, and/or other similar personality rights; however, to
          the extent possible, the Licensor waives and/or agrees not to
          assert any such rights held by the Licensor to the limited
          extent necessary to allow You to exercise the Licensed
          Rights, but not otherwise.

       2. Patent and trademark rights are not licensed under this
          Public License.

       3. To the extent possible, the Licensor waives any right to
          collect royalties from You for the exercise of the Licensed
          Rights, whether directly or through a collecting society
          under any voluntary or waivable statutory or compulsory
          licensing scheme. In all other cases the Licensor expressly
          reserves any right to collect such royalties.


Section 3 -- License Conditions.

Your exercise of the Licensed Rights is expressly made subject to the
following conditions.

  a. Attribution.

       1. If You Share the Licensed Material (including in modified
          form), You must:

            a. retain the following if it is supplied by the Licensor
               with the Licensed Material:

                 i. identification of the creator(s) of the Licensed
                    Material and any others designated to receive
                    attribution, in any reasonable manner requested by
                    the Licensor (including by pseudonym if
                    designated);

                ii. a copyright notice;

               iii. a notice that refers to this Public License;

                iv. a notice that refers to the disclaimer of
                    warranties;

                 v. a URI or hyperlink to the Licensed Material to the
                    extent reasonably practicable;

            b. indicate if You modified the Licensed Material and
               retain an indication of any previous modifications; and

            c. indicate the Licensed Material is licensed under this
               Public License, and include the text of, or the URI or
               hyperlink to, this Public License.

       2. You may satisfy the conditions in Section 3(a)(1) in any
          reasonable manner based on the medium, means, and context in
          which You Share the Licensed Material. For example, it may be
          reasonable to satisfy the conditions by providing a URI or
          hyperlink to a resource that includes the required
          information.

       3. If requested by the Licensor, You must remove any of the
          information required by Section 3(a)(1)(A) to the extent
          reasonably practicable.

       4. If You Share Adapted Material You produce, the Adapter's
          License You apply must not prevent recipients of the Adapted
          Material from complying with this Public License.


Section 4 -- Sui Generis Database Rights.

Where the Licensed Rights include Sui Generis Database Rights that
apply to Your use of the Licensed Material:

  a. for the avoidance of doubt, Section 2(a)(1) grants You the right
     to extract, reuse, reproduce, and Share all or a substantial
     portion of the contents of the database;

  b. if You include all or a substantial portion of the database
     contents in a database in which You have Sui Generis Database
     Rights, then the database in which You have Sui Generis Database
     Rights (but not its individual contents) is Adapted Material; and

  c. You must comply with the conditions in Section 3(a) if You Share
     all or a substantial portion of the contents of the database.

For the avoidance of doubt, this Section 4 supplements and does not
replace Your obligations under this Public License where the Licensed
Rights include other Copyright and Similar Rights.


Section 5 -- Disclaimer of Warranties and Limitation of Liability.

  a. UNLESS OTHERWISE SEPARATELY UNDERTAKEN BY THE LICENSOR, TO THE
     EXTENT POSSIBLE, THE LICENSOR OFFERS THE LICENSED MATERIAL AS-IS
     AND AS-AVAILABLE, AND MAKES NO REPRESENTATIONS OR WARRANTIES OF
     ANY KIND CONCERNING THE LICENSED MATERIAL, WHETHER EXPRESS,
     IMPLIED, STATUTORY, OR OTHER. THIS INCLUDES, WITHOUT LIMITATION,
     WARRANTIES OF TITLE, MERCHANTABILITY, FITNESS FOR A PARTICULAR
     PURPOSE, NON-INFRINGEMENT, ABSENCE OF LATENT OR OTHER DEFECTS,
     ACCURACY, OR THE PRESENCE OR ABSENCE OF ERRORS, WHETHER OR NOT
     KNOWN OR DISCOVERABLE. WHERE DISCLAIMERS OF WARRANTIES ARE NOT
     ALLOWED IN FULL OR IN PART, THIS DISCLAIMER MAY NOT APPLY TO YOU.

  b. TO THE EXTENT POSSIBLE, IN NO EVENT WILL THE LICENSOR BE LIABLE
     TO YOU ON ANY LEGAL THEORY (INCLUDING, WITHOUT LIMITATION,
     NEGLIGENCE) OR OTHERWISE FOR ANY DIRECT, SPECIAL, INDIRECT,
     INCIDENTAL, CONSEQUENTIAL, PUNITIVE, EXEMPLARY, OR OTHER LOSSES,
     COSTS, EXPENSES, OR DAMAGES ARISING OUT OF THIS PUBLIC LICENSE OR
     USE OF THE LICENSED MATERIAL, EVEN IF THE LICENSOR HAS BEEN
     ADVISED OF THE POSSIBILITY OF SUCH LOSSES, COSTS, EXPENSES, OR
     DAMAGES. WHERE A LIMITATION OF LIABILITY IS NOT ALLOWED IN FULL OR
     IN PART, THIS LIMITATION MAY NOT APPLY TO YOU.

  c. The disclaimer of warranties and limitation of liability provided
     above shall be interpreted in a manner that, to the extent
     possible, most closely approximates an absolute disclaimer and
     waiver of all liability.


Section 6 -- Term and Termination.

  a. This Public License applies for the term of the Copyright and
     Similar Rights licensed here. However, if You fail to comply with
     this Public License, then Your rights under this Public License
     terminate automatically.

  b. Where Your right to use the Licensed Material has terminated under
     Section 6(a), it reinstates:

       1. automatically as of the date the violation is cured, provided
          it is cured within 30 days of Your discovery of the
          violation; or

       2. upon express reinstatement by the Licensor.

     For the avoidance of doubt, this Section 6(b) does not affect any
     right the Licensor may have to seek remedies for Your violations
     of this Public License.

  c. For the avoidance of doubt, the Licensor may also offer the
     Licensed Material under separate terms or conditions or stop
     distributing the Licensed Material at any time; however, doing so
     will not terminate this Public License.

  d. Sections 1, 5, 6, 7, and 8 survive termination of this Public
     License.


Section 7 -- Other Terms and Conditions.

  a. The Licensor shall not be bound by any additional or different
     terms or conditions communicated by You unless expressly agreed.

  b. Any arrangements, understandings, or agreements regarding the
     Licensed Material not stated herein are separate from and
     independent of the terms and conditions of this Public License.


Section 8 -- Interpretation.

  a. For the avoidance of doubt, this Public License does not, and
     shall not be interpreted to, reduce, limit, restrict, or impose
     conditions on any use of the Licensed Material that could lawfully
     be made without permission under this Public License.

  b. To the extent possible, if any provision of this Public License is
     deemed unenforceable, it shall be automatically reformed to the
     minimum extent necessary to make it enforceable. If the provision
     cannot be reformed, it shall be severed from this Public License
     without affecting the enforceability of the remaining terms and
     conditions.

  c. No term or condition of this Public License will be waived and no
     failure to comply consented to unless expressly agreed to by the
     Licensor.

  d. Nothing in this Public License constitutes or may be interpreted
     as a limitation upon, or waiver of, any privileges and immunities
     that apply to the Licensor or You, including from the legal
     processes of any jurisdiction or authority.


=======================================================================

Creative Commons is not a party to its public
licenses. Notwithstanding, Creative Commons may elect to apply one of
its public licenses to material it publishes and in those instances
will be considered the “Licensor.” The text of the Creative Commons
public licenses is dedicated to the public domain under the CC0 Public
Domain Dedication. Except for the limited purpose of indicating that
material is shared under a Creative Commons public license or as
otherwise permitted by the Creative Commons policies published at
creativecommons.org/policies, Creative Commons does not authorize the
use of the trademark "Creative Commons" or any other trademark or logo
of Creative Commons without its prior written consent including,
without limitation, in connection with any unauthorized modifications
to any of its public licenses or any other arrangements,
understandings, or agreements concerning use of licensed material. For
the avoidance of doubt, this paragraph does not form part of the
public licenses.

Creative Commons may be contacted at creativecommons.org.


-/

section
-- Labo.Blueprint
namespace LaboBP

def T (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def Tp (p : ℤ) (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (p * x + 1) / 2

def T5 : ℤ → ℤ := Tp 5

def pw (f : ℤ → ℤ) (x : ℤ) : ℕ → List Bool
  | 0 => []
  | n + 1 => (x % 2 == 1) :: pw f (f x) n

def C : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 3 ^ (w.count true) else 0) + 2 * C w

def Csum (w : List Bool) : ℕ :=
  ∑ i ∈ Finset.range w.length,
    if w.getD i false then 2 ^ i * 3 ^ ((w.drop (i + 1)).count true) else 0

def d (w : List Bool) : ℤ := 2 ^ w.length - 3 ^ (w.count true)

def Follows (x : ℤ) (w : List Bool) : Prop := pw T x w.length = w

instance (x : ℤ) (w : List Bool) : Decidable (Follows x w) :=
  inferInstanceAs (Decidable (pw T x w.length = w))

def C_eq_Csum_statement : Prop := ∀ w : List Bool, C w = Csum w

def B1_statement : Prop :=
  ∀ (x : ℤ) (w : List Bool), Follows x w →
    2 ^ w.length * T^[w.length] x = 3 ^ (w.count true) * x + (C w : ℤ)

def B2_statement : Prop :=
  ∀ (x : ℤ) (w : List Bool), Follows x w → (T^[w.length] x = x ↔ x * d w = (C w : ℤ))

def B3_statement : Prop :=
  ∀ (x : ℤ) (w : List Bool), 0 < x → Follows x w → w ≠ [] → T^[w.length] x = x → 0 < d w

def TrivialWord (w : List Bool) : Prop :=
  ∃ k n : ℕ, w = (List.replicate k [true, false]).flatten.rotate n

def Tstar : Prop :=
  ∀ w : List Bool, 0 < d w → true ∈ w → d w ∣ (C w : ℤ) → TrivialWord w

def PositiveCyclesTrivial : Prop :=
  ∀ x : ℤ, 0 < x → ∀ n : ℕ, 0 < n → T^[n] x = x → x = 1 ∨ x = 2

def B5_statement : Prop := Tstar ↔ PositiveCyclesTrivial

def ParityBits_statement : Prop :=
  ∀ p : ℤ, Odd p → ∀ (k : ℕ) (x y : ℤ), pw (Tp p) x k = pw (Tp p) y k ↔ (2 : ℤ) ^ k ∣ x - y

def ParityBitsSurj_statement : Prop :=
  ∀ p : ℤ, Odd p → ∀ w : List Bool, ∃ x : ℤ, pw (Tp p) x w.length = w



end LaboBP
end

section
-- Steiner.Steiner_Enonces
namespace Steiner

open LaboBP

def CircuitCycle (n : ℤ) (k l : ℕ) : Prop :=
  (∀ i < k, Odd (T^[i] n)) ∧ (∀ i < l, Even (T^[k + i] n)) ∧ T^[k + l] n = n

def DavisonEq (k l : ℕ) (h : ℤ) : Prop :=
  ((2 : ℤ) ^ (k + l) - 3 ^ k) * h = 2 ^ l - 1

def oneBlock (k l : ℕ) : List Bool := List.replicate k true ++ List.replicate l false

noncomputable def Lam (k l : ℕ) : ℝ := ((k + l : ℕ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3

def H_Rhin : Prop :=
  ∀ u₁ u₂ : ℤ, 2 ≤ max |u₁| |u₂| →
    ((max |u₁| |u₂| : ℤ) : ℝ) ^ (-(133 / 10 : ℝ)) ≤ |(u₁ : ℝ) * Real.log 2 + (u₂ : ℝ) * Real.log 3|

def circuit_iff : Prop :=
  ∀ (n : ℤ) (k l : ℕ), 1 ≤ k → (CircuitCycle n k l ↔ ∃ h : ℤ, n + 1 = 2 ^ k * h ∧ DavisonEq k l h)

def ineq4 : Prop :=
  ∀ (k l : ℕ) (h : ℤ), 1 ≤ k → 1 ≤ l → 1 ≤ h → DavisonEq k l h →
    0 < Lam k l ∧ Lam k l < 1 / ((2 : ℝ) ^ k * h - 1) ∧ 1 / ((2 : ℝ) ^ k * h - 1) ≤ 1 / ((2 : ℝ) ^ k - 1)

def convergent4 : Prop :=
  ∀ k l : ℕ, 4 ≤ k → 0 < Lam k l → Lam k l < 1 / ((2 : ℝ) ^ k - 1) →
    ∃ m : ℕ, ((k + l : ℕ) : ℚ) / k = (Real.logb 2 3).convergent m

def rhin_k_le : Prop :=
  H_Rhin → ∀ (k l : ℕ) (h : ℤ), 1 ≤ k → 1 ≤ l → h ≠ 0 → DavisonEq k l h → k ≤ 108

def steiner_small : Prop :=
  ∀ (k l : ℕ) (h : ℤ), 1 ≤ k → k ≤ 20000 → 1 ≤ l → 1 ≤ h → DavisonEq k l h → k = 1 ∧ l = 1 ∧ h = 1

def steiner : Prop :=
  H_Rhin → ∀ (k l : ℕ) (h : ℤ), 1 ≤ k → 1 ≤ l → 1 ≤ h → DavisonEq k l h → k = 1 ∧ l = 1 ∧ h = 1

def steiner_int : Prop :=
  H_Rhin → ∀ (k l : ℕ) (h : ℤ), 1 ≤ k → DavisonEq k l h →
    (l = 0 ∧ h = 0) ∨ (k = 1 ∧ l = 1 ∧ h = 1) ∨ (k = 2 ∧ l = 1 ∧ h = -1)

def steiner_cycle : Prop :=
  H_Rhin → ∀ (n : ℤ) (k l : ℕ), 0 < n → 1 ≤ k → CircuitCycle n k l → n = 1 ∧ k = 1 ∧ l = 1

def steiner_cycle_small : Prop :=
  ∀ (n : ℤ) (k l : ℕ), 0 < n → 1 ≤ k → k ≤ 20000 → CircuitCycle n k l → n = 1 ∧ k = 1 ∧ l = 1

def steiner_cycle_int : Prop :=
  H_Rhin → ∀ (n : ℤ) (k l : ℕ), 1 ≤ k → CircuitCycle n k l →
    (n = -1 ∧ l = 0) ∨ (n = 1 ∧ k = 1 ∧ l = 1) ∨ (n = -5 ∧ k = 2 ∧ l = 1)

def circuit_large : Prop :=
  ∀ (n : ℤ) (k l : ℕ), 0 < n → 1 ≤ k → CircuitCycle n k l → n ≠ 1 → 2 ^ 20001 - 1 ≤ n

def tstar_circuit : Prop :=
  H_Rhin → ∀ k l : ℕ, 0 < d (oneBlock k l) → true ∈ oneBlock k l →
    d (oneBlock k l) ∣ (C (oneBlock k l) : ℤ) → TrivialWord (oneBlock k l)

end Steiner
end

section
-- Logs23.TwoLog_Enonces
namespace Logs23

open Steiner

def two_log_lower : Prop :=
  ∀ b₁ b₂ : ℕ, 2 ^ 334 ≤ b₂ →
    Real.exp (-(10 ^ 12 * ((Nat.log 2 b₂ + 1 : ℕ) : ℝ) ^ 5)) ≤
      |(b₁ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3|

def lam_lower_large : Prop :=
  ∀ k l : ℕ, 2 ^ 334 ≤ k → 1 / ((2 : ℝ) ^ k - 1) ≤ |Lam k l|

end Logs23
end

section
-- Logs23.Logs23_Enonces
namespace Logs23

open Steiner LaboBP

def pBr : ℕ :=
  7075648572877059919177282639679936234273371429152254350020918875159741651922223841987201299719166766

def qBr : ℕ :=
  4464237210443557913445974161134855053365712428483203741240064204646931348649280801574011068200682601

def pBr' : ℕ :=
  100503145492375000798721301105204469272055612770110310199489733016535938908007507750788779148681720787

def qBr' : ℕ :=
  63410424818660492580825542274682247263205981867410584037516082787822549765875074521441459392200135171

def bridge_gap : Prop :=
  ∀ (k : ℕ) (L : ℤ), 0 < k → k < qBr' →
    |(pBr : ℝ) * Real.log 2 - (qBr : ℝ) * Real.log 3| ≤ |(L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|

def bridge_value : Prop :=
  (1 : ℝ) / 10 ^ 101 ≤ |(pBr : ℝ) * Real.log 2 - (qBr : ℝ) * Real.log 3|

def lam_lower_bridge : Prop :=
  ∀ k l : ℕ, 20000 < k → k < qBr' → 1 / ((2 : ℝ) ^ k - 1) ≤ |Lam k l|

def steiner_bridge : Prop :=
  ∀ (k l : ℕ) (h : ℤ), 1 ≤ k → k < qBr' → 1 ≤ l → 1 ≤ h → DavisonEq k l h → k = 1 ∧ l = 1 ∧ h = 1

def steiner_cycle_bridge : Prop :=
  ∀ (n : ℤ) (k l : ℕ), 0 < n → 1 ≤ k → k < qBr' → CircuitCycle n k l → n = 1 ∧ k = 1 ∧ l = 1

def lam_lower : Prop :=
  ∀ k l : ℕ, 20000 < k → 1 / ((2 : ℝ) ^ k - 1) ≤ |Lam k l|

def steiner_nh : Prop :=
  ∀ (k l : ℕ) (h : ℤ), 1 ≤ k → 1 ≤ l → 1 ≤ h → DavisonEq k l h → k = 1 ∧ l = 1 ∧ h = 1

def steiner_int_nh : Prop :=
  ∀ (k l : ℕ) (h : ℤ), 1 ≤ k → DavisonEq k l h →
    (l = 0 ∧ h = 0) ∨ (k = 1 ∧ l = 1 ∧ h = 1) ∨ (k = 2 ∧ l = 1 ∧ h = -1)

def steiner_cycle_nh : Prop :=
  ∀ (n : ℤ) (k l : ℕ), 0 < n → 1 ≤ k → CircuitCycle n k l → n = 1 ∧ k = 1 ∧ l = 1

def steiner_cycle_int_nh : Prop :=
  ∀ (n : ℤ) (k l : ℕ), 1 ≤ k → CircuitCycle n k l →
    (n = -1 ∧ l = 0) ∨ (n = 1 ∧ k = 1 ∧ l = 1) ∨ (n = -5 ∧ k = 2 ∧ l = 1)

def tstar_circuit_nh : Prop :=
  ∀ k l : ℕ, 0 < d (oneBlock k l) → true ∈ oneBlock k l →
    d (oneBlock k l) ∣ (C (oneBlock k l) : ℤ) → TrivialWord (oneBlock k l)

def reduction : Prop :=
  lam_lower → steiner_nh ∧ steiner_int_nh ∧ steiner_cycle_nh ∧ steiner_cycle_int_nh ∧ tstar_circuit_nh

end Logs23
end

section
-- Logs23.Encadrements
namespace Logs23

def atanhSum (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => atanhSum x n + x ^ (2 * n + 1) / (2 * n + 1)

theorem atanhSum_cast (x : ℚ) (n : ℕ) :
    ((atanhSum x n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (x : ℝ) ^ (2 * i + 1) / (2 * i + 1) := by
  induction n with
  | zero => simp [atanhSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [atanhSum]
    push_cast
    ring

theorem half_log_bounds {x : ℚ} (h₀ : 0 ≤ x) (h₁ : x < 1) (n : ℕ) :
    ((atanhSum x n : ℚ) : ℝ) ≤ 1 / 2 * Real.log ((1 + x) / (1 - x)) ∧
      1 / 2 * Real.log ((1 + x) / (1 - x)) ≤
        ((atanhSum x n + x ^ (2 * n + 1) / (1 - x ^ 2) : ℚ) : ℝ) := by
  have h₀' : (0 : ℝ) ≤ x := by exact_mod_cast h₀
  have h₁' : (x : ℝ) < 1 := by exact_mod_cast h₁
  refine ⟨?_, ?_⟩
  · rw [atanhSum_cast]
    exact Real.sum_range_le_log_div h₀' h₁' n
  · push_cast
    rw [atanhSum_cast]
    exact Real.log_div_le_sum_range_add h₀' h₁' n

def L2lo : ℚ := 2 * atanhSum (1 / 3) 221
 
def L2hi : ℚ := 2 * (atanhSum (1 / 3) 221 + (1 / 3) ^ (2 * 221 + 1) / (1 - (1 / 3) ^ 2))
 
def L32lo : ℚ := 2 * atanhSum (1 / 5) 155
 
def L32hi : ℚ := 2 * (atanhSum (1 / 5) 155 + (1 / 5) ^ (2 * 155 + 1) / (1 - (1 / 5) ^ 2))

theorem log_two_bounds : (L2lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (L2hi : ℝ) := by
  obtain ⟨h1, h2⟩ := half_log_bounds (x := 1 / 3) (by norm_num) (by norm_num) 221
  have e : (1 + ((1 / 3 : ℚ) : ℝ)) / (1 - ((1 / 3 : ℚ) : ℝ)) = 2 := by norm_num
  rw [e] at h1 h2
  unfold L2lo L2hi
  push_cast at h1 h2 ⊢
  constructor <;> linarith

theorem log_three_halves_bounds : (L32lo : ℝ) ≤ Real.log (3 / 2) ∧ Real.log (3 / 2) ≤ (L32hi : ℝ) := by
  obtain ⟨h1, h2⟩ := half_log_bounds (x := 1 / 5) (by norm_num) (by norm_num) 155
  have e : (1 + ((1 / 5 : ℚ) : ℝ)) / (1 - ((1 / 5 : ℚ) : ℝ)) = 3 / 2 := by norm_num
  rw [e] at h1 h2
  unfold L32lo L32hi
  push_cast at h1 h2 ⊢
  constructor <;> linarith

theorem log_three_eq : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

theorem log_three_bounds :
    ((L2lo + L32lo : ℚ) : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ ((L2hi + L32hi : ℚ) : ℝ) := by
  obtain ⟨a, b⟩ := log_two_bounds
  obtain ⟨c, d⟩ := log_three_halves_bounds
  rw [log_three_eq]
  push_cast
  constructor <;> linarith

theorem widths : L2hi - L2lo < 1 / 10 ^ 211 ∧ L32hi - L32lo < 1 / 10 ^ 211 := by
  decide +kernel

end Logs23
end

section
-- Logs23.Pont
namespace Logs23

open Steiner

theorem abs_le_of_signs {e₁ e₂ : ℝ} (h₁ : e₁ < 0) (h₂ : 0 < e₂) {a b : ℤ} (ha : a ≠ 0) (hab : a * b ≤ 0) :
    |e₁| ≤ |(a : ℝ) * e₁ + (b : ℝ) * e₂| := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hb : 0 ≤ b := by
      by_contra hb
      rw [not_le] at hb
      nlinarith
    have ha' : (a : ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
    have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
    rw [abs_of_neg h₁, abs_of_nonneg (by nlinarith)]
    nlinarith
  · have hb : b ≤ 0 := by
      by_contra hb
      rw [not_le] at hb
      nlinarith
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
    have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast hb
    rw [abs_of_neg h₁, abs_of_nonpos (by nlinarith)]
    nlinarith

theorem gap_of_unimodular {p q p' q' : ℕ} (hu : (p' : ℤ) * q - p * q' = 1)
    (h₁ : (p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 < 0)
    (h₂ : 0 < (p' : ℝ) * Real.log 2 - (q' : ℝ) * Real.log 3)
    (k : ℕ) (L : ℤ) (hk : 0 < k) (hk' : k < q') :
    |(p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3| ≤ |(L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  set a : ℤ := p' * k - L * q' with ha
  set b : ℤ := q * L - p * k with hb
  have hk_eq : (k : ℤ) = a * q + b * q' := by
    rw [ha, hb]
    linear_combination (-(k : ℤ)) * hu
  have hq' : (0 : ℤ) < q' := by exact_mod_cast (by omega : 0 < q')
  have hq : (0 : ℤ) ≤ q := by positivity
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  have hk1 : (k : ℤ) < q' := by exact_mod_cast hk'
  
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hk_eq
    rcases lt_trichotomy b 0 with hb0 | hb0 | hb0
    · nlinarith
    · rw [hb0, zero_mul] at hk_eq; omega
    · nlinarith
  
  have hab : a * b ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    rcases lt_or_gt_of_ne ha0 with han | hap
    · have hbn : b < 0 := by
        by_contra hb0; rw [not_lt] at hb0; nlinarith
      nlinarith
    · have hbp : 0 < b := by
        by_contra hb0; rw [not_lt] at hb0; nlinarith
      nlinarith
  have hcast : ((p' : ℝ) * q - p * q') = 1 := by exact_mod_cast hu
  have hid : (L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 =
      (a : ℝ) * ((p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3) +
        (b : ℝ) * ((p' : ℝ) * Real.log 2 - (q' : ℝ) * Real.log 3) := by
    rw [ha, hb]
    push_cast
    linear_combination (-((L : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)) * hcast
  rw [hid]
  exact abs_le_of_signs h₁ h₂ ha0 hab

theorem unimod_br : (pBr' : ℤ) * qBr - pBr * qBr' = 1 := by decide +kernel

theorem e₁_rat : (pBr : ℚ) * L2hi - qBr * (L2lo + L32lo) ≤ -(1 / 10 ^ 101) := by decide +kernel

theorem e₂_rat : 0 < (pBr' : ℚ) * L2lo - qBr' * (L2hi + L32hi) := by decide +kernel

theorem e₁_le : (pBr : ℝ) * Real.log 2 - (qBr : ℝ) * Real.log 3 ≤ -(1 / 10 ^ 101) := by
  obtain ⟨-, h2⟩ := log_two_bounds
  obtain ⟨h3, -⟩ := log_three_bounds
  have hr : ((pBr : ℚ) * L2hi - qBr * (L2lo + L32lo) : ℝ) ≤ ((-(1 / 10 ^ 101) : ℚ) : ℝ) := by
    exact_mod_cast e₁_rat
  push_cast at hr h3
  have hp : (0 : ℝ) ≤ pBr := by positivity
  have hq : (0 : ℝ) ≤ qBr := by positivity
  nlinarith

theorem e₂_pos : 0 < (pBr' : ℝ) * Real.log 2 - (qBr' : ℝ) * Real.log 3 := by
  obtain ⟨h1, -⟩ := log_two_bounds
  obtain ⟨-, h4⟩ := log_three_bounds
  have hr : ((0 : ℚ) : ℝ) < ((pBr' : ℚ) * L2lo - qBr' * (L2hi + L32hi) : ℝ) := by
    exact_mod_cast e₂_rat
  push_cast at hr h4
  have hp : (0 : ℝ) ≤ pBr' := by positivity
  have hq : (0 : ℝ) ≤ qBr' := by positivity
  nlinarith

theorem bridge_value_thm : bridge_value := by
  have h := e₁_le
  rw [bridge_value, abs_of_neg (by linarith)]
  linarith

theorem bridge_gap_thm : bridge_gap := by
  intro k L hk hk'
  have h₁ : (pBr : ℝ) * Real.log 2 - (qBr : ℝ) * Real.log 3 < 0 := by
    have := e₁_le
    have : (0 : ℝ) < 1 / 10 ^ 101 := by positivity
    linarith
  exact gap_of_unimodular unimod_br h₁ e₂_pos k L hk hk'

theorem two_pow_big {k : ℕ} (hk : 20000 < k) : (10 : ℝ) ^ 101 ≤ (2 : ℝ) ^ k - 1 := by
  have h : (10 : ℕ) ^ 101 + 1 ≤ 2 ^ 400 := by decide +kernel
  have h' : (2 : ℕ) ^ 400 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : (10 : ℝ) ^ 101 + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast h.trans h'
  linarith

set_option maxRecDepth 4000 in
theorem lam_lower_bridge_thm : lam_lower_bridge := by
  intro k l hk hk'
  have hgap := bridge_gap_thm k ((k + l : ℕ) : ℤ) (by omega) hk'
  have hval := bridge_value_thm
  have hLam : |(((k + l : ℕ) : ℤ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| = |Lam k l| := by
    unfold Lam; push_cast; ring_nf
  rw [hLam] at hgap
  have hb := two_pow_big hk
  have h10 : (0 : ℝ) < 10 ^ 101 := by positivity
  calc 1 / ((2 : ℝ) ^ k - 1) ≤ 1 / 10 ^ 101 := one_div_le_one_div_of_le h10 hb
    _ ≤ |Lam k l| := hval.trans hgap

end Logs23
end

section
-- Steiner.Dynamique
namespace Steiner

open LaboBP

theorem T_odd_eq (a : ℤ) : T (2 * a + 1) = 3 * a + 2 := by
  unfold T
  split_ifs with h <;> omega

theorem T_even_eq (a : ℤ) : T (2 * a) = a := by
  unfold T
  split_ifs with h <;> omega

theorem two_mul_T_odd {x : ℤ} (hx : Odd x) : 2 * T x = 3 * x + 1 := by
  obtain ⟨a, rfl⟩ := hx
  rw [T_odd_eq]
  ring

theorem two_mul_T_even {x : ℤ} (hx : Even x) : 2 * T x = x := by
  obtain ⟨a, rfl⟩ := hx
  rw [← two_mul, T_even_eq]

theorem run_odd (n : ℤ) (k : ℕ) (hodd : ∀ i < k, Odd (T^[i] n)) :
    ∀ i ≤ k, 2 ^ i * (T^[i] n + 1) = 3 ^ i * (n + 1) := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := two_mul_T_odd (hodd i (by omega))
    rw [Function.iterate_succ_apply']
    calc (2 : ℤ) ^ (i + 1) * (T (T^[i] n) + 1) = 2 ^ i * (2 * T (T^[i] n) + 2) := by ring
      _ = 3 * (2 ^ i * (T^[i] n + 1)) := by rw [h2]; ring
      _ = 3 ^ (i + 1) * (n + 1) := by rw [h1]; ring

theorem run_even (y : ℤ) (l : ℕ) (heven : ∀ i < l, Even (T^[i] y)) :
    ∀ i ≤ l, 2 ^ i * T^[i] y = y := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := two_mul_T_even (heven i (by omega))
    rw [Function.iterate_succ_apply']
    calc (2 : ℤ) ^ (i + 1) * T (T^[i] y) = 2 ^ i * (2 * T (T^[i] y)) := by ring
      _ = y := by rw [h2, h1]

theorem iterate_split (n : ℤ) (k i : ℕ) : T^[k + i] n = T^[i] (T^[k] n) := by
  rw [add_comm, Function.iterate_add_apply]

theorem odd_phase (h : ℤ) (k : ℕ) :
    ∀ i ≤ k, T^[i] (2 ^ k * h - 1) = 3 ^ i * 2 ^ (k - i) * h - 1 := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
    have hj' : k - (i + 1) = j := by omega
    rw [hj, hj']
    have : (3 : ℤ) ^ i * 2 ^ (j + 1) * h - 1 = 2 * (3 ^ i * 2 ^ j * h - 1) + 1 := by ring
    rw [this, T_odd_eq]
    ring

theorem even_phase (n : ℤ) (l : ℕ) : ∀ i ≤ l, T^[i] (2 ^ l * n) = 2 ^ (l - i) * n := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, l - i = j + 1 := ⟨l - i - 1, by omega⟩
    have hj' : l - (i + 1) = j := by omega
    rw [hj, hj', pow_succ, mul_comm (2 ^ j : ℤ) 2, mul_assoc, T_even_eq]

theorem coprime_two_three_pow (k : ℕ) : IsCoprime ((2 : ℤ) ^ k) (3 ^ k) :=
  (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)).pow

theorem circuit_iff_thm : circuit_iff := by
  intro n k l hk
  constructor
  · rintro ⟨hodd, heven, hcyc⟩
    have e1 := run_odd n k hodd k le_rfl
    have hdvd : (2 : ℤ) ^ k ∣ n + 1 :=
      (coprime_two_three_pow k).dvd_of_dvd_mul_left ⟨T^[k] n + 1, by rw [← e1]⟩
    obtain ⟨h, hh⟩ := hdvd
    refine ⟨h, hh, ?_⟩
    have e2 : T^[k] n + 1 = 3 ^ k * h := by
      have h2k : (2 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
      apply mul_left_cancel₀ h2k
      rw [e1, hh]; ring
    have heven' : ∀ i < l, Even (T^[i] (T^[k] n)) := fun i hi => by
      rw [← iterate_split]; exact heven i hi
    have e3 := run_even (T^[k] n) l heven' l le_rfl
    rw [← iterate_split, hcyc] at e3
    unfold DavisonEq
    rw [pow_add]
    linear_combination (-(2 : ℤ) ^ l) * hh + e3 + e2
  · rintro ⟨h, hh, heq⟩
    have hn : n = 2 ^ k * h - 1 := by linarith
    have hodd : ∀ i < k, Odd (T^[i] n) := by
      intro i hi
      rw [hn, odd_phase h k i hi.le]
      obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
      rw [hj]
      exact ⟨3 ^ i * 2 ^ j * h - 1, by ring⟩
    have hk' : T^[k] n = 2 ^ l * n := by
      rw [hn, odd_phase h k k le_rfl, Nat.sub_self, pow_zero, mul_one]
      unfold DavisonEq at heq
      rw [pow_add] at heq
      linear_combination -heq
    have hev : ∀ i ≤ l, T^[k + i] n = 2 ^ (l - i) * n := fun i hi => by
      rw [iterate_split, hk', even_phase n l i hi]
    refine ⟨hodd, fun i hi => ?_, ?_⟩
    · rw [hev i hi.le]
      obtain ⟨j, hj⟩ : ∃ j, l - i = j + 1 := ⟨l - i - 1, by omega⟩
      rw [hj]
      exact ⟨2 ^ j * n, by ring⟩
    · rw [hev l le_rfl, Nat.sub_self, pow_zero, one_mul]

end Steiner
end

section
-- Steiner.Fini
namespace Steiner

def Lk (k : ℕ) : ℕ := k * 1584962500721156181453738943947816508759 / 10 ^ 39 + 1

def posOK (k : ℕ) : Bool :=
  decide (2 ^ Lk k / 2 ≤ 3 ^ k) && decide (3 ^ k < 2 ^ Lk k) &&
    decide (3 ^ k - 2 ^ k < (2 ^ Lk k - 3 ^ k) * (2 ^ k - 1))

def negOK (k : ℕ) : Bool :=
  decide (2 ^ Lk k / 2 < 3 ^ k) && decide (3 ^ k - 2 ^ k < (3 ^ k - 2 ^ Lk k / 2) * (2 ^ k + 1))

def chk (k : ℕ) : Bool := posOK k && (k == 2 || negOK k)

def allChk : ℕ → Bool
  | 0 => true
  | 1 => true
  | n + 2 => chk (n + 2) && allChk (n + 1)

theorem allChk_spec : ∀ N, allChk N = true → ∀ k, 2 ≤ k → k ≤ N → chk k = true := by
  intro N
  induction N with
  | zero => intro _ k h1 h2; omega
  | succ N ih =>
    intro hN k h1 h2
    match N, hN, ih with
    | 0, _, _ => omega
    | N + 1, hN, ih =>
      simp only [allChk, Bool.and_eq_true] at hN
      rcases Nat.lt_or_ge k (N + 2) with h | h
      · exact ih hN.2 k h1 (by omega)
      · obtain rfl : k = N + 2 := by omega
        exact hN.1

theorem allChk_20000 : allChk 20000 = true := by decide +kernel

theorem chk_of_le {k : ℕ} (h1 : 2 ≤ k) (h2 : k ≤ 20000) : chk k = true :=
  allChk_spec 20000 allChk_20000 k h1 h2

theorem pow_half {M : ℕ} (h : 1 ≤ M) : 2 ^ M / 2 = 2 ^ (M - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, M = j + 1 := ⟨M - 1, by omega⟩
  simp [pow_succ]

theorem pos_exclude {k L : ℕ} (hk : 1 ≤ k) (hok : posOK k = true) (h1 : 3 ^ k < 2 ^ L)
    (h2 : (2 ^ L - 3 ^ k) * (2 ^ k - 1) ≤ 3 ^ k - 2 ^ k) : False := by
  simp only [posOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hA, hB⟩, hC⟩ := hok
  set M := Lk k with hM
  have hM1 : 1 ≤ M := by simp [hM, Lk]
  have hhalf : 2 ^ M / 2 = 2 ^ (M - 1) := pow_half hM1
  rw [hhalf] at hA
  have hs : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  
  have hML : M ≤ L := by
    by_contra hlt
    have : 2 ^ L ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rcases Nat.eq_or_lt_of_le hML with heq | hlt
  · subst heq; omega
  · 
    have : 2 ^ (M + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hlt
    rw [pow_succ] at this
    have h3 : 3 ^ k - 2 ^ k < 2 ^ L - 3 ^ k := by omega
    have h4 : 2 ^ L - 3 ^ k ≤ (2 ^ L - 3 ^ k) * (2 ^ k - 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem neg_exclude {k L : ℕ} (hk : 1 ≤ k) (hok : posOK k = true) (hneg : negOK k = true)
    (h1 : 2 ^ L < 3 ^ k) (h2 : (3 ^ k - 2 ^ L) * (2 ^ k + 1) ≤ 3 ^ k - 2 ^ k) : False := by
  simp only [posOK, negOK, Bool.and_eq_true, decide_eq_true_eq] at hok hneg
  obtain ⟨⟨hA, hB⟩, -⟩ := hok
  obtain ⟨-, hD⟩ := hneg
  set M := Lk k with hM
  have hM1 : 1 ≤ M := by simp [hM, Lk]
  have hhalf : 2 ^ M / 2 = 2 ^ (M - 1) := pow_half hM1
  rw [hhalf] at hA hD
  have hs : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  
  have hL1 : 3 ^ k < 2 ^ (L + 1) := by
    by_contra hge
    rw [not_lt] at hge
    rw [pow_succ] at hge
    have h5 : (3 ^ k - 2 ^ L) * 3 ≤ (3 ^ k - 2 ^ L) * (2 ^ k + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  
  have hLM : L < M := by
    by_contra hge
    rw [not_lt] at hge
    have : 2 ^ M ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hge
    omega
  have hML : M - 1 ≤ L := by
    by_contra hlt
    rw [not_le] at hlt
    have : 2 ^ (L + 1) ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain rfl : L = M - 1 := by omega
  omega

end Steiner
end

section
-- Steiner.Analyse
namespace Steiner

theorem pos_facts {k l : ℕ} {h : ℤ} (hl : 1 ≤ l) (hh : 1 ≤ h) (he : DavisonEq k l h) :
    0 < (2 : ℤ) ^ (k + l) - 3 ^ k ∧ ((2 : ℤ) ^ (k + l) - 3 ^ k) * (2 ^ k * h - 1) = 3 ^ k - 2 ^ k := by
  unfold DavisonEq at he
  have h2l : (2 : ℤ) ≤ 2 ^ l := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
  refine ⟨?_, ?_⟩
  · by_contra hD
    rw [not_lt] at hD
    nlinarith
  · rw [pow_add] at he ⊢
    linear_combination (2 : ℤ) ^ k * he

theorem neg_facts {k l : ℕ} {h : ℤ} (hl : 1 ≤ l) (hh : h ≤ -1) (he : DavisonEq k l h) :
    0 < (3 : ℤ) ^ k - 2 ^ (k + l) ∧ ((3 : ℤ) ^ k - 2 ^ (k + l)) * (2 ^ k * (-h) + 1) = 3 ^ k - 2 ^ k := by
  unfold DavisonEq at he
  have h2l : (2 : ℤ) ≤ 2 ^ l := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
  refine ⟨?_, ?_⟩
  · by_contra hE
    rw [not_lt] at hE
    nlinarith
  · rw [pow_add] at he ⊢
    linear_combination (2 : ℤ) ^ k * he

theorem Lam_eq (k l : ℕ) : Lam k l = Real.log ((2 : ℝ) ^ (k + l) / 3 ^ k) := by
  unfold Lam
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]

theorem Lam_pos_le {k l : ℕ} (h : (3 : ℝ) ^ k < 2 ^ (k + l)) :
    0 < Lam k l ∧ Lam k l ≤ ((2 : ℝ) ^ (k + l) - 3 ^ k) / 3 ^ k := by
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  rw [Lam_eq]
  refine ⟨Real.log_pos ((one_lt_div h3).mpr h), ?_⟩
  calc Real.log ((2 : ℝ) ^ (k + l) / 3 ^ k) ≤ (2 : ℝ) ^ (k + l) / 3 ^ k - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
    _ = ((2 : ℝ) ^ (k + l) - 3 ^ k) / 3 ^ k := by field_simp

theorem Lam_neg_le {k l : ℕ} (h : (2 : ℝ) ^ (k + l) < 3 ^ k) :
    Lam k l < 0 ∧ -Lam k l ≤ ((3 : ℝ) ^ k - 2 ^ (k + l)) / 2 ^ (k + l) := by
  have h2 : (0 : ℝ) < 2 ^ (k + l) := by positivity
  have hneg : -Lam k l = Real.log ((3 : ℝ) ^ k / 2 ^ (k + l)) := by
    unfold Lam
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    ring
  have hpos : 0 < Real.log ((3 : ℝ) ^ k / 2 ^ (k + l)) := Real.log_pos ((one_lt_div h2).mpr h)
  refine ⟨by linarith, ?_⟩
  rw [hneg]
  calc Real.log ((3 : ℝ) ^ k / 2 ^ (k + l)) ≤ (3 : ℝ) ^ k / 2 ^ (k + l) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
    _ = ((3 : ℝ) ^ k - 2 ^ (k + l)) / 2 ^ (k + l) := by field_simp

theorem ineq4_thm : ineq4 := by
  intro k l h hk hl hh he
  obtain ⟨hD, hDn⟩ := pos_facts hl hh he
  have hDr : (0 : ℝ) < (2 : ℝ) ^ (k + l) - 3 ^ k := by exact_mod_cast hD
  have hDnr : ((2 : ℝ) ^ (k + l) - 3 ^ k) * (2 ^ k * h - 1) = 3 ^ k - 2 ^ k := by exact_mod_cast hDn
  have h2k : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hn1 : (2 : ℝ) ^ k - 1 ≤ 2 ^ k * h - 1 := by nlinarith
  have hn0 : (0 : ℝ) < 2 ^ k - 1 := by linarith
  obtain ⟨hpos, hle⟩ := Lam_pos_le (k := k) (l := l) (by linarith)
  refine ⟨hpos, ?_, one_div_le_one_div_of_le hn0 hn1⟩
  calc Lam k l ≤ ((2 : ℝ) ^ (k + l) - 3 ^ k) / 3 ^ k := hle
    _ < 1 / ((2 : ℝ) ^ k * h - 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by linarith)]
      have : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith

theorem three_mul_add_one_le_two_pow (k : ℕ) (hk : 4 ≤ k) : 3 * k + 1 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

theorem convergent4_thm : convergent4 := by
  intro k l hk hpos hlt
  apply Real.exists_rat_eq_convergent
  set q : ℚ := ((k + l : ℕ) : ℚ) / k with hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2 : (0 : ℝ) < Real.log 2 := by linarith
  
  have hdiff : Real.logb 2 3 - (q : ℝ) = -Lam k l / (k * Real.log 2) := by
    rw [hq, Real.logb]
    push_cast
    unfold Lam
    push_cast
    field_simp
    ring
  
  have hden : (q.den : ℝ) ≤ k := by
    have hq' : q = Rat.divInt ((k + l : ℕ) : ℤ) (k : ℤ) := by
      rw [Rat.divInt_eq_div, hq]; push_cast; rfl
    have hdvd : ((q.den : ℕ) : ℤ) ∣ (k : ℤ) := by rw [hq']; exact Rat.den_dvd _ _
    have : q.den ≤ k := by
      have := Int.le_of_dvd (by exact_mod_cast (by omega : 0 < k)) hdvd
      exact_mod_cast this
    exact_mod_cast this
  have hden0 : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  
  have h3k : (3 * k + 1 : ℝ) ≤ 2 ^ k := by exact_mod_cast three_mul_add_one_le_two_pow k hk
  have hkey : 2 * k * Lam k l < Real.log 2 := by
    have hn0 : (0 : ℝ) < 2 ^ k - 1 := by linarith
    have h1 : 2 * k * Lam k l < 2 * k * (1 / ((2 : ℝ) ^ k - 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
    have h2 : 2 * k * (1 / ((2 : ℝ) ^ k - 1)) ≤ Real.log 2 := by
      rw [mul_one_div, div_le_iff₀ hn0]
      nlinarith
    linarith
  rw [hdiff, abs_div, abs_neg, abs_of_pos hpos, abs_of_pos (by positivity)]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdk : (q.den : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ hden0.le hden 2
  nlinarith

theorem rhin_apply (hR : H_Rhin) {k l : ℕ} (hl : 1 ≤ l) (hk : 1 ≤ k) :
    1 / ((k + l : ℕ) : ℝ) ^ 14 ≤ |Lam k l| := by
  have hmax : max |((k + l : ℕ) : ℤ)| |(-(k : ℤ))| = ((k + l : ℕ) : ℤ) := by
    rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact max_eq_left (by push_cast; omega)
  have h := hR ((k + l : ℕ) : ℤ) (-(k : ℤ)) (by rw [hmax]; push_cast; omega)
  rw [hmax] at h
  have hL1 : (1 : ℝ) ≤ ((k + l : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + l)
  have h14 : ((k + l : ℕ) : ℝ) ^ (-(14 : ℝ)) ≤ ((k + l : ℕ) : ℝ) ^ (-(133 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hrw : ((k + l : ℕ) : ℝ) ^ (-(14 : ℝ)) = 1 / ((k + l : ℕ) : ℝ) ^ 14 := by
    rw [Real.rpow_neg (by positivity), one_div]
    norm_cast
  have hLam : |(((k + l : ℕ) : ℤ) : ℝ) * Real.log 2 + ((-(k : ℤ) : ℤ) : ℝ) * Real.log 3| = |Lam k l| := by
    unfold Lam; push_cast; ring_nf
  rw [hLam, Int.cast_natCast] at h
  rw [← hrw]
  exact h14.trans h

theorem rhin_pos (hR : H_Rhin) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h1 : (3 : ℝ) ^ k < 2 ^ (k + l))
    (h2 : ((2 : ℝ) ^ (k + l) - 3 ^ k) * (2 ^ k - 1) ≤ 3 ^ k - 2 ^ k) :
    (2 : ℝ) ^ k - 1 < ((k + l : ℕ) : ℝ) ^ 14 := by
  obtain ⟨hpos, hle⟩ := Lam_pos_le h1
  have hR' := rhin_apply hR hl hk
  rw [abs_of_pos hpos] at hR'
  have hD : (0 : ℝ) < 2 ^ (k + l) - 3 ^ k := by linarith
  have hL : (0 : ℝ) < ((k + l : ℕ) : ℝ) ^ 14 := by positivity
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  
  have hA : (3 : ℝ) ^ k ≤ ((2 : ℝ) ^ (k + l) - 3 ^ k) * ((k + l : ℕ) : ℝ) ^ 14 := by
    have := hR'.trans hle
    rw [div_le_div_iff₀ hL h3] at this
    linarith
  
  have hB : ((2 : ℝ) ^ (k + l) - 3 ^ k) * (2 ^ k - 1) < ((2 : ℝ) ^ (k + l) - 3 ^ k) * ((k + l : ℕ) : ℝ) ^ 14 := by
    linarith
  exact lt_of_mul_lt_mul_left hB hD.le

theorem rhin_neg (hR : H_Rhin) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h1 : (2 : ℝ) ^ (k + l) < 3 ^ k)
    (h2 : ((3 : ℝ) ^ k - 2 ^ (k + l)) * (2 ^ k + 1) ≤ 3 ^ k - 2 ^ k) :
    (2 : ℝ) ^ k < ((k + l : ℕ) : ℝ) ^ 14 := by
  obtain ⟨hneg, hle⟩ := Lam_neg_le h1
  have hR' := rhin_apply hR hl hk
  rw [abs_of_neg hneg] at hR'
  have hE : (0 : ℝ) < 3 ^ k - 2 ^ (k + l) := by linarith
  have hL : (0 : ℝ) < ((k + l : ℕ) : ℝ) ^ 14 := by positivity
  have h2L : (0 : ℝ) < 2 ^ (k + l) := by positivity
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  
  have hA : (2 : ℝ) ^ (k + l) ≤ ((3 : ℝ) ^ k - 2 ^ (k + l)) * ((k + l : ℕ) : ℝ) ^ 14 := by
    have := hR'.trans hle
    rw [div_le_div_iff₀ hL h2L] at this
    linarith
  
  have hB : ((3 : ℝ) ^ k - 2 ^ (k + l)) * (2 ^ k + 1) <
      ((3 : ℝ) ^ k - 2 ^ (k + l)) * (((k + l : ℕ) : ℝ) ^ 14 + 1) := by
    nlinarith
  have := lt_of_mul_lt_mul_left hB hE.le
  linarith

theorem big (k : ℕ) (hk : 109 ≤ k) : (2 * k) ^ 14 + 1 < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h28 : (28 * (k + 1)) ^ 14 ≤ (29 * k) ^ 14 := Nat.pow_le_pow_left (by omega) 14
    rw [mul_pow, mul_pow] at h28
    have h29 : (29 : ℕ) ^ 14 ≤ 2 * 28 ^ 14 := by norm_num
    have hk1 : (k + 1) ^ 14 ≤ 2 * k ^ 14 := by
      have : 28 ^ 14 * (k + 1) ^ 14 ≤ 28 ^ 14 * (2 * k ^ 14) := by
        calc 28 ^ 14 * (k + 1) ^ 14 ≤ 29 ^ 14 * k ^ 14 := h28
          _ ≤ 2 * 28 ^ 14 * k ^ 14 := Nat.mul_le_mul_right _ h29
          _ = 28 ^ 14 * (2 * k ^ 14) := by ring
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    have : (2 * (k + 1)) ^ 14 ≤ 2 * (2 * k) ^ 14 := by
      rw [mul_pow, mul_pow]
      calc 2 ^ 14 * (k + 1) ^ 14 ≤ 2 ^ 14 * (2 * k ^ 14) := Nat.mul_le_mul_left _ hk1
        _ = 2 * (2 ^ 14 * k ^ 14) := by ring
    rw [pow_succ (2 : ℕ) k]
    omega

theorem rhin_k_le_thm : rhin_k_le := by
  intro hR k l h hk hl hh0 he
  by_contra hk108
  rw [not_le] at hk108
  have hbig := big k hk108
  rcases lt_or_gt_of_ne hh0 with hneg | hpos
  · obtain ⟨hE, hEn⟩ := neg_facts hl (by omega) he
    
    have hEle : ((3 : ℤ) ^ k - 2 ^ (k + l)) * (2 ^ k + 1) ≤ 3 ^ k - 2 ^ k := by
      rw [← hEn]
      apply mul_le_mul_of_nonneg_left _ hE.le
      have : (1 : ℤ) ≤ -h := by omega
      nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) k]
    have h1 : (2 : ℝ) ^ (k + l) < 3 ^ k := by
      have : (2 : ℤ) ^ (k + l) < 3 ^ k := by linarith
      exact_mod_cast this
    have h2 : ((3 : ℝ) ^ k - 2 ^ (k + l)) * (2 ^ k + 1) ≤ 3 ^ k - 2 ^ k := by exact_mod_cast hEle
    have hr := rhin_neg hR hk hl h1 h2
    
    have hL : k + l ≤ 2 * k := by
      have : 2 ^ (k + l) < 2 ^ (2 * k) := by
        have h' : (2 : ℕ) ^ (k + l) < 3 ^ k := by exact_mod_cast h1
        calc 2 ^ (k + l) < 3 ^ k := h'
          _ ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
          _ = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
      exact ((Nat.pow_lt_pow_iff_right (by norm_num)).mp this).le
    have hLr : ((k + l : ℕ) : ℝ) ^ 14 ≤ ((2 * k : ℕ) : ℝ) ^ 14 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hL) 14
    have : (2 : ℝ) ^ k < ((2 * k : ℕ) : ℝ) ^ 14 := lt_of_lt_of_le hr hLr
    have : 2 ^ k < (2 * k) ^ 14 := by exact_mod_cast this
    omega
  · obtain ⟨hD, hDn⟩ := pos_facts hl (by omega) he
    have hDle : ((2 : ℤ) ^ (k + l) - 3 ^ k) * (2 ^ k - 1) ≤ 3 ^ k - 2 ^ k := by
      rw [← hDn]
      apply mul_le_mul_of_nonneg_left _ hD.le
      have : (1 : ℤ) ≤ h := by omega
      nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) k]
    have h1 : (3 : ℝ) ^ k < 2 ^ (k + l) := by
      have : (3 : ℤ) ^ k < 2 ^ (k + l) := by linarith
      exact_mod_cast this
    have h2 : ((2 : ℝ) ^ (k + l) - 3 ^ k) * (2 ^ k - 1) ≤ 3 ^ k - 2 ^ k := by exact_mod_cast hDle
    have hr := rhin_pos hR hk hl h1 h2
    
    have hL : k + l ≤ 2 * k := by
      have h2k1 : (1 : ℤ) ≤ 2 ^ k - 1 := by
        have : (2 : ℤ) ≤ 2 ^ k := by
          calc (2 : ℤ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
        linarith
      have hDle' : (2 : ℤ) ^ (k + l) - 3 ^ k ≤ 3 ^ k - 2 ^ k := by nlinarith
      have h43 : (3 : ℤ) ^ k ≤ 4 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have : (2 : ℤ) ^ (k + l) < 2 ^ (2 * k + 1) := by
        rw [pow_succ, pow_mul]
        norm_num
        nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) k]
      have : (2 : ℕ) ^ (k + l) < 2 ^ (2 * k + 1) := by exact_mod_cast this
      have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
      omega
    have hLr : ((k + l : ℕ) : ℝ) ^ 14 ≤ ((2 * k : ℕ) : ℝ) ^ 14 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hL) 14
    have : (2 : ℝ) ^ k - 1 < ((2 * k : ℕ) : ℝ) ^ 14 := lt_of_lt_of_le hr hLr
    have : (2 : ℝ) ^ k < ((2 * k : ℕ) : ℝ) ^ 14 + 1 := by linarith
    have : 2 ^ k < (2 * k) ^ 14 + 1 := by exact_mod_cast this
    omega

end Steiner
end

section
-- Steiner.Principal
namespace Steiner

open LaboBP

theorem two_le_two_pow {k : ℕ} (hk : 1 ≤ k) : (2 : ℤ) ≤ 2 ^ k := by
  calc (2 : ℤ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk

theorem pos_le {k l : ℕ} {h : ℤ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hh : 1 ≤ h) (he : DavisonEq k l h) :
    0 < (2 : ℤ) ^ (k + l) - 3 ^ k ∧ ((2 : ℤ) ^ (k + l) - 3 ^ k) * (2 ^ k - 1) ≤ 3 ^ k - 2 ^ k := by
  obtain ⟨hD, hDn⟩ := pos_facts hl hh he
  refine ⟨hD, ?_⟩
  rw [← hDn]
  exact mul_le_mul_of_nonneg_left (by nlinarith [two_le_two_pow hk]) hD.le

theorem neg_le {k l : ℕ} {h : ℤ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hh : h ≤ -1) (he : DavisonEq k l h) :
    0 < (3 : ℤ) ^ k - 2 ^ (k + l) ∧ ((3 : ℤ) ^ k - 2 ^ (k + l)) * (2 ^ k + 1) ≤ 3 ^ k - 2 ^ k := by
  obtain ⟨hE, hEn⟩ := neg_facts hl hh he
  refine ⟨hE, ?_⟩
  rw [← hEn]
  exact mul_le_mul_of_nonneg_left (by nlinarith [two_le_two_pow hk]) hE.le

theorem pos_nat {k L : ℕ} (hD : 0 < (2 : ℤ) ^ L - 3 ^ k)
    (hle : ((2 : ℤ) ^ L - 3 ^ k) * (2 ^ k - 1) ≤ 3 ^ k - 2 ^ k) :
    3 ^ k < 2 ^ L ∧ (2 ^ L - 3 ^ k) * (2 ^ k - 1) ≤ 3 ^ k - 2 ^ k := by
  have h1 : 3 ^ k < 2 ^ L := by
    exact_mod_cast (show (3 : ℤ) ^ k < 2 ^ L by linarith)
  refine ⟨h1, ?_⟩
  have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  zify [h1.le, h23, h1k]
  exact hle

theorem neg_nat {k L : ℕ} (hE : 0 < (3 : ℤ) ^ k - 2 ^ L)
    (hle : ((3 : ℤ) ^ k - 2 ^ L) * (2 ^ k + 1) ≤ 3 ^ k - 2 ^ k) :
    2 ^ L < 3 ^ k ∧ (3 ^ k - 2 ^ L) * (2 ^ k + 1) ≤ 3 ^ k - 2 ^ k := by
  have h1 : 2 ^ L < 3 ^ k := by
    exact_mod_cast (show (2 : ℤ) ^ L < 3 ^ k by linarith)
  refine ⟨h1, ?_⟩
  have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  zify [h1.le, h23]
  exact hle

theorem posOK_of_le {k : ℕ} (h1 : 2 ≤ k) (h2 : k ≤ 20000) : posOK k = true := by
  have := chk_of_le h1 h2
  simp only [chk, Bool.and_eq_true] at this
  exact this.1

theorem negOK_of_le {k : ℕ} (h1 : 3 ≤ k) (h2 : k ≤ 20000) : negOK k = true := by
  have := chk_of_le (by omega) h2
  simp only [chk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  rcases this.2 with h | h
  · omega
  · exact h

theorem steiner_small_thm : steiner_small := by
  intro k l h hk hk2 hl hh he
  obtain ⟨hD, hle⟩ := pos_le hk hl hh he
  rcases Nat.lt_or_ge k 2 with hk1 | hk1
  · obtain rfl : k = 1 := by omega
    
    obtain rfl : l = 1 := by
      by_contra hl1
      have : (2 : ℤ) ^ 3 ≤ 2 ^ (1 + l) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hle this
      linarith
    unfold DavisonEq at he
    norm_num at he
    exact ⟨rfl, rfl, he⟩
  · obtain ⟨h1, h2⟩ := pos_nat hD hle
    exact (pos_exclude hk (posOK_of_le hk1 hk2) h1 h2).elim

theorem steiner_thm : steiner := by
  intro hR k l h hk hl hh he
  rcases Nat.lt_or_ge 20000 k with hbig | hsmall
  · have := rhin_k_le_thm hR k l h hk hl (by omega) he
    omega
  · exact steiner_small_thm k l h hk hsmall hl hh he

theorem steiner_int_thm : steiner_int := by
  intro hR k l h hk he
  rcases Nat.eq_zero_or_pos l with hl0 | hl
  · subst hl0
    left
    refine ⟨rfl, ?_⟩
    unfold DavisonEq at he
    have h23 : (2 : ℤ) ^ k < 3 ^ k := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    simp only [add_zero, pow_zero, sub_self] at he
    rcases mul_eq_zero.mp he with h0 | h0
    · linarith
    · exact h0
  · rcases lt_trichotomy h 0 with hneg | h0 | hpos
    · right; right
      obtain ⟨hE, hle⟩ := neg_le hk hl (by omega) he
      rcases Nat.lt_or_ge k 3 with hk3 | hk3
      · 
        have h2l : (2 : ℤ) ^ (k + 2) ≤ 2 ^ (k + l) ∨ l = 1 := by
          rcases Nat.lt_or_ge l 2 with hl2 | hl2
          · right; omega
          · left; exact pow_le_pow_right₀ (by norm_num) (by omega)
        interval_cases k
        · 
          have : (2 : ℤ) ^ 2 ≤ 2 ^ (1 + l) := pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at hE this
          linarith
        · 
          rcases h2l with h2l | rfl
          · norm_num at hE h2l
            linarith
          · unfold DavisonEq at he
            norm_num at he
            exact ⟨rfl, rfl, by linarith⟩
      · rcases Nat.lt_or_ge 20000 k with hbig | hsmall
        · have := rhin_k_le_thm hR k l h hk hl (by omega) he
          omega
        · obtain ⟨h1, h2⟩ := neg_nat hE hle
          exact (neg_exclude hk (posOK_of_le (by omega) hsmall) (negOK_of_le hk3 hsmall) h1 h2).elim
    · subst h0
      unfold DavisonEq at he
      have : (2 : ℤ) ≤ 2 ^ l := two_le_two_pow hl
      simp at he
      linarith
    · right; left
      exact steiner_thm hR k l h hk hl hpos he

theorem circuit_pos {n : ℤ} {k l : ℕ} {h : ℤ} (hn : 0 < n) (hk : 1 ≤ k) (hh : n + 1 = 2 ^ k * h)
    (he : DavisonEq k l h) : 1 ≤ h ∧ 1 ≤ l := by
  have h2k : (0 : ℤ) < 2 ^ k := by positivity
  have hpos : 0 < h := by
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith
  refine ⟨hpos, ?_⟩
  by_contra hl
  obtain rfl : l = 0 := by omega
  unfold DavisonEq at he
  have h23 : (2 : ℤ) ^ k < 3 ^ k := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  simp only [add_zero, pow_zero, sub_self] at he
  rcases mul_eq_zero.mp he with h0 | h0
  · linarith
  · omega

theorem steiner_cycle_thm : steiner_cycle := by
  intro hR n k l hn hk hc
  obtain ⟨h, hh, he⟩ := (circuit_iff_thm n k l hk).mp hc
  obtain ⟨h1, hl⟩ := circuit_pos hn hk hh he
  obtain ⟨rfl, rfl, rfl⟩ := steiner_thm hR k l h hk hl h1 he
  refine ⟨by norm_num at hh; linarith, rfl, rfl⟩

theorem steiner_cycle_small_thm : steiner_cycle_small := by
  intro n k l hn hk hk2 hc
  obtain ⟨h, hh, he⟩ := (circuit_iff_thm n k l hk).mp hc
  obtain ⟨h1, hl⟩ := circuit_pos hn hk hh he
  obtain ⟨rfl, rfl, rfl⟩ := steiner_small_thm k l h hk hk2 hl h1 he
  refine ⟨by norm_num at hh; linarith, rfl, rfl⟩

theorem steiner_cycle_int_thm : steiner_cycle_int := by
  intro hR n k l hk hc
  obtain ⟨h, hh, he⟩ := (circuit_iff_thm n k l hk).mp hc
  rcases steiner_int_thm hR k l h hk he with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · left; exact ⟨by linarith, rfl⟩
  · right; left; exact ⟨by norm_num at hh; linarith, rfl, rfl⟩
  · right; right; exact ⟨by norm_num at hh; linarith, rfl, rfl⟩

theorem circuit_large_thm : circuit_large := by
  intro n k l hn hk hc hn1
  rcases Nat.lt_or_ge 20000 k with hbig | hsmall
  · obtain ⟨h, hh, he⟩ := (circuit_iff_thm n k l hk).mp hc
    obtain ⟨h1, -⟩ := circuit_pos hn hk hh he
    have hpow : (2 : ℤ) ^ 20001 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2k : (0 : ℤ) < 2 ^ k := by positivity
    have : (2 : ℤ) ^ k ≤ 2 ^ k * h := le_mul_of_one_le_right h2k.le h1
    generalize (2 : ℤ) ^ 20001 = B at hpow ⊢
    linarith
  · exact absurd (steiner_cycle_small_thm n k l hn hk hsmall hc).1 hn1

theorem count_oneBlock (k l : ℕ) : (oneBlock k l).count true = k := by
  simp [oneBlock, List.count_replicate]

theorem length_oneBlock (k l : ℕ) : (oneBlock k l).length = k + l := by
  simp [oneBlock]

theorem C_zeros (l : ℕ) : C (List.replicate l false) = 0 := by
  induction l with
  | zero => rfl
  | succ l ih => simp [List.replicate_succ, C, ih]

theorem C_oneBlock (k l : ℕ) : (C (oneBlock k l) : ℤ) = 3 ^ k - 2 ^ k := by
  induction k with
  | zero => simp [oneBlock, C_zeros]
  | succ k ih =>
    have hw : oneBlock (k + 1) l = true :: oneBlock k l := by
      simp [oneBlock, List.replicate_succ]
    rw [hw, C, count_oneBlock]
    push_cast
    rw [ih]
    simp only [ite_true]
    ring

theorem d_oneBlock (k l : ℕ) : d (oneBlock k l) = 2 ^ (k + l) - 3 ^ k := by
  rw [d, length_oneBlock, count_oneBlock]

theorem tstar_circuit_thm : tstar_circuit := by
  intro hR k l hd htrue hdvd
  rw [d_oneBlock] at hd hdvd
  rw [C_oneBlock] at hdvd
  have hk : 1 ≤ k := by
    by_contra hk0
    obtain rfl : k = 0 := by omega
    simp [oneBlock] at htrue
  have hl : 1 ≤ l := by
    by_contra hl0
    obtain rfl : l = 0 := by omega
    have : (2 : ℤ) ^ k < 3 ^ k := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    simp at hd
    linarith
  obtain ⟨x, hx⟩ := hdvd
  
  have hodd : Odd ((2 : ℤ) ^ (k + l) - 3 ^ k) := by
    have h3 : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide)
    have h2 : Even ((2 : ℤ) ^ (k + l)) := (even_two).pow_of_ne_zero (by omega)
    exact h2.sub_odd h3
  have hcop : IsCoprime ((2 : ℤ) ^ k) ((2 : ℤ) ^ (k + l) - 3 ^ k) := by
    obtain ⟨m, hm⟩ := hodd
    have h2 : IsCoprime (2 : ℤ) ((2 : ℤ) ^ (k + l) - 3 ^ k) := ⟨-m, 1, by rw [hm]; ring⟩
    exact h2.pow_left
  
  have hkey : (2 : ℤ) ^ k * (2 ^ l - 1) = ((2 : ℤ) ^ (k + l) - 3 ^ k) * (1 + x) := by
    rw [pow_add] at hx ⊢
    linear_combination hx
  obtain ⟨h, hh⟩ := hcop.dvd_of_dvd_mul_left ⟨2 ^ l - 1, hkey.symm⟩
  have heq : DavisonEq k l h := by
    unfold DavisonEq
    have h2k : (2 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    apply mul_left_cancel₀ h2k
    rw [hkey, hh]
    ring
  have h1 : 1 ≤ h := by
    have h2l : (2 : ℤ) ≤ 2 ^ l := two_le_two_pow hl
    unfold DavisonEq at heq
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  obtain ⟨rfl, rfl, -⟩ := steiner_thm hR k l h hk hl h1 heq
  exact ⟨1, 0, rfl⟩

end Steiner
end

section
-- Logs23.Principal
namespace Logs23

open Steiner LaboBP

theorem lam_small {k l : ℕ} {h : ℤ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hh : h ≠ 0) (he : DavisonEq k l h) :
    |Lam k l| < 1 / ((2 : ℝ) ^ k - 1) := by
  have h2k : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · obtain ⟨hE, hEn⟩ := neg_facts hl (by omega) he
    have hEr : (0 : ℝ) < (3 : ℝ) ^ k - 2 ^ (k + l) := by exact_mod_cast hE
    have hEnr : ((3 : ℝ) ^ k - 2 ^ (k + l)) * (2 ^ k * (-(h : ℝ)) + 1) = 3 ^ k - 2 ^ k := by
      exact_mod_cast hEn
    have hmh : (1 : ℝ) ≤ -(h : ℝ) := by
      have : (1 : ℤ) ≤ -h := by omega
      exact_mod_cast this
    
    have hEle : ((3 : ℝ) ^ k - 2 ^ (k + l)) * (2 ^ k + 1) ≤ 3 ^ k - 2 ^ k := by
      rw [← hEnr]
      apply mul_le_mul_of_nonneg_left _ hEr.le
      nlinarith
    obtain ⟨hlt, hle⟩ := Lam_neg_le (k := k) (l := l) (by linarith)
    have h2L : (0 : ℝ) < 2 ^ (k + l) := by positivity
    have h2k1 : (0 : ℝ) < 2 ^ k - 1 := by linarith
    
    have hfin : ((3 : ℝ) ^ k - 2 ^ (k + l)) / 2 ^ (k + l) < 1 / ((2 : ℝ) ^ k - 1) := by
      rw [div_lt_div_iff₀ h2L h2k1]
      nlinarith
    rw [abs_of_neg hlt]
    linarith
  · obtain ⟨hpos', hlt, -⟩ := ineq4_thm k l h hk hl (by omega) he
    have hle := (ineq4_thm k l h hk hl (by omega) he).2.2
    rw [abs_of_pos hpos']
    exact lt_of_lt_of_le hlt hle

theorem k_le_of_lam (B : ℕ → Prop) (hL : ∀ k l : ℕ, 20000 < k → B k → 1 / ((2 : ℝ) ^ k - 1) ≤ |Lam k l|)
    {k l : ℕ} {h : ℤ} (hk : 1 ≤ k) (hB : B k) (hl : 1 ≤ l) (hh : h ≠ 0) (he : DavisonEq k l h) :
    k ≤ 20000 := by
  by_contra hbig
  rw [not_le] at hbig
  have := hL k l hbig hB
  have := lam_small hk hl hh he
  linarith

theorem steiner_gen (B : ℕ → Prop) (hL : ∀ k l : ℕ, 20000 < k → B k → 1 / ((2 : ℝ) ^ k - 1) ≤ |Lam k l|) :
    ∀ (k l : ℕ) (h : ℤ), 1 ≤ k → B k → 1 ≤ l → 1 ≤ h → DavisonEq k l h → k = 1 ∧ l = 1 ∧ h = 1 := by
  intro k l h hk hB hl hh he
  exact steiner_small_thm k l h hk (k_le_of_lam B hL hk hB hl (by omega) he) hl hh he

theorem steiner_int_gen (B : ℕ → Prop)
    (hL : ∀ k l : ℕ, 20000 < k → B k → 1 / ((2 : ℝ) ^ k - 1) ≤ |Lam k l|) :
    ∀ (k l : ℕ) (h : ℤ), 1 ≤ k → B k → DavisonEq k l h →
      (l = 0 ∧ h = 0) ∨ (k = 1 ∧ l = 1 ∧ h = 1) ∨ (k = 2 ∧ l = 1 ∧ h = -1) := by
  intro k l h hk hB he
  rcases Nat.eq_zero_or_pos l with hl0 | hl
  · subst hl0
    left
    refine ⟨rfl, ?_⟩
    unfold DavisonEq at he
    have h23 : (2 : ℤ) ^ k < 3 ^ k := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    simp only [add_zero, pow_zero, sub_self] at he
    rcases mul_eq_zero.mp he with h0 | h0
    · linarith
    · exact h0
  · rcases lt_trichotomy h 0 with hneg | h0 | hpos
    · right; right
      obtain ⟨hE, hle⟩ := neg_le hk hl (by omega) he
      rcases Nat.lt_or_ge k 3 with hk3 | hk3
      · 
        have h2l : (2 : ℤ) ^ (k + 2) ≤ 2 ^ (k + l) ∨ l = 1 := by
          rcases Nat.lt_or_ge l 2 with hl2 | hl2
          · right; omega
          · left; exact pow_le_pow_right₀ (by norm_num) (by omega)
        interval_cases k
        · 
          have : (2 : ℤ) ^ 2 ≤ 2 ^ (1 + l) := pow_le_pow_right₀ (by norm_num) (by omega)
          norm_num at hE this
          linarith
        · 
          rcases h2l with h2l | rfl
          · norm_num at hE h2l
            linarith
          · unfold DavisonEq at he
            norm_num at he
            exact ⟨rfl, rfl, by linarith⟩
      · have hsmall := k_le_of_lam B hL hk hB hl (by omega) he
        obtain ⟨h1, h2⟩ := neg_nat hE hle
        exact (neg_exclude hk (posOK_of_le (by omega) hsmall) (negOK_of_le hk3 hsmall) h1 h2).elim
    · subst h0
      unfold DavisonEq at he
      have : (2 : ℤ) ≤ 2 ^ l := two_le_two_pow hl
      simp at he
      linarith
    · right; left
      exact steiner_gen B hL k l h hk hB hl hpos he

theorem steiner_cycle_gen (B : ℕ → Prop)
    (hL : ∀ k l : ℕ, 20000 < k → B k → 1 / ((2 : ℝ) ^ k - 1) ≤ |Lam k l|) :
    ∀ (n : ℤ) (k l : ℕ), 0 < n → 1 ≤ k → B k → CircuitCycle n k l → n = 1 ∧ k = 1 ∧ l = 1 := by
  intro n k l hn hk hB hc
  obtain ⟨h, hh, he⟩ := (circuit_iff_thm n k l hk).mp hc
  obtain ⟨h1, hl⟩ := circuit_pos hn hk hh he
  obtain ⟨rfl, rfl, rfl⟩ := steiner_gen B hL k l h hk hB hl h1 he
  refine ⟨by norm_num at hh; linarith, rfl, rfl⟩

theorem steiner_cycle_int_gen (B : ℕ → Prop)
    (hL : ∀ k l : ℕ, 20000 < k → B k → 1 / ((2 : ℝ) ^ k - 1) ≤ |Lam k l|) :
    ∀ (n : ℤ) (k l : ℕ), 1 ≤ k → B k → CircuitCycle n k l →
      (n = -1 ∧ l = 0) ∨ (n = 1 ∧ k = 1 ∧ l = 1) ∨ (n = -5 ∧ k = 2 ∧ l = 1) := by
  intro n k l hk hB hc
  obtain ⟨h, hh, he⟩ := (circuit_iff_thm n k l hk).mp hc
  rcases steiner_int_gen B hL k l h hk hB he with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · left; exact ⟨by linarith, rfl⟩
  · right; left; exact ⟨by norm_num at hh; linarith, rfl, rfl⟩
  · right; right; exact ⟨by norm_num at hh; linarith, rfl, rfl⟩

theorem tstar_circuit_gen (B : ℕ → Prop)
    (hL : ∀ k l : ℕ, 20000 < k → B k → 1 / ((2 : ℝ) ^ k - 1) ≤ |Lam k l|) :
    ∀ k l : ℕ, B k → 0 < d (oneBlock k l) → true ∈ oneBlock k l →
      d (oneBlock k l) ∣ (C (oneBlock k l) : ℤ) → TrivialWord (oneBlock k l) := by
  intro k l hB hd htrue hdvd
  rw [d_oneBlock] at hd hdvd
  rw [C_oneBlock] at hdvd
  have hk : 1 ≤ k := by
    by_contra hk0
    obtain rfl : k = 0 := by omega
    simp [oneBlock] at htrue
  have hl : 1 ≤ l := by
    by_contra hl0
    obtain rfl : l = 0 := by omega
    have : (2 : ℤ) ^ k < 3 ^ k := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    simp at hd
    linarith
  obtain ⟨x, hx⟩ := hdvd
  
  have hodd : Odd ((2 : ℤ) ^ (k + l) - 3 ^ k) := by
    have h3 : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide)
    have h2 : Even ((2 : ℤ) ^ (k + l)) := (even_two).pow_of_ne_zero (by omega)
    exact h2.sub_odd h3
  have hcop : IsCoprime ((2 : ℤ) ^ k) ((2 : ℤ) ^ (k + l) - 3 ^ k) := by
    obtain ⟨m, hm⟩ := hodd
    have h2 : IsCoprime (2 : ℤ) ((2 : ℤ) ^ (k + l) - 3 ^ k) := ⟨-m, 1, by rw [hm]; ring⟩
    exact h2.pow_left
  
  have hkey : (2 : ℤ) ^ k * (2 ^ l - 1) = ((2 : ℤ) ^ (k + l) - 3 ^ k) * (1 + x) := by
    rw [pow_add] at hx ⊢
    linear_combination hx
  obtain ⟨h, hh⟩ := hcop.dvd_of_dvd_mul_left ⟨2 ^ l - 1, hkey.symm⟩
  have heq : DavisonEq k l h := by
    unfold DavisonEq
    have h2k : (2 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    apply mul_left_cancel₀ h2k
    rw [hkey, hh]
    ring
  have h1 : 1 ≤ h := by
    have h2l : (2 : ℤ) ≤ 2 ^ l := two_le_two_pow hl
    unfold DavisonEq at heq
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  obtain ⟨rfl, rfl, -⟩ := steiner_gen B hL k l h hk hB hl h1 heq
  exact ⟨1, 0, rfl⟩

theorem steiner_bridge_thm : steiner_bridge :=
  steiner_gen (· < qBr') lam_lower_bridge_thm

theorem steiner_cycle_bridge_thm : steiner_cycle_bridge :=
  steiner_cycle_gen (· < qBr') lam_lower_bridge_thm

theorem reduction_thm : reduction := by
  intro hL
  have hL' : ∀ k l : ℕ, 20000 < k → True → 1 / ((2 : ℝ) ^ k - 1) ≤ |Lam k l| :=
    fun k l hk _ => hL k l hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k l h hk hl hh he
    exact steiner_gen (fun _ => True) hL' k l h hk trivial hl hh he
  · intro k l h hk he
    exact steiner_int_gen (fun _ => True) hL' k l h hk trivial he
  · intro n k l hn hk hc
    exact steiner_cycle_gen (fun _ => True) hL' n k l hn hk trivial hc
  · intro n k l hk hc
    exact steiner_cycle_int_gen (fun _ => True) hL' n k l hk trivial hc
  · intro k l hd htrue hdvd
    exact tstar_circuit_gen (fun _ => True) hL' k l trivial hd htrue hdvd

end Logs23
end

section
-- Logs23.CauchyBinet
namespace Logs23

open Matrix Finset Equiv

variable {R : Type*} [CommRing R]

abbrev Subsets (N n : ℕ) := {Q : Finset (Fin n) // Q.card = N}

abbrev enum {N n : ℕ} (Q : Subsets N n) : Fin N → Fin n := fun i => Q.1.orderEmbOfFin Q.2 i

theorem det_mul_eq_sum_fun {N n : ℕ} (A : Matrix (Fin N) (Fin n) R) (B : Matrix (Fin n) (Fin N) R) :
    (A * B).det = ∑ f : Fin N → Fin n, (A.submatrix id f).det * ∏ j, B (f j) j := by
  simp only [det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum, submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

theorem det_submatrix_eq_zero_of_not_injective {N n : ℕ} (A : Matrix (Fin N) (Fin n) R)
    {f : Fin N → Fin n} (hf : ¬ Function.Injective f) : (A.submatrix id f).det = 0 := by
  rw [Function.Injective] at hf
  push Not at hf
  obtain ⟨i, j, hij, hne⟩ := hf
  exact det_zero_of_column_eq hne (fun k => by simp [hij])

theorem enum_injective {N n : ℕ} (Q : Subsets N n) : Function.Injective (enum Q) :=
  (Q.1.orderEmbOfFin Q.2).injective

theorem range_enum {N n : ℕ} (Q : Subsets N n) : Set.range (enum Q) = Q.1 :=
  Finset.range_orderEmbOfFin Q.1 Q.2

theorem det_mul_eq_sum_subsets {N n : ℕ} (A : Matrix (Fin N) (Fin n) R) (B : Matrix (Fin n) (Fin N) R) :
    (A * B).det = ∑ Q : Subsets N n, (A.submatrix id (enum Q)).det * (B.submatrix (enum Q) id).det := by
  set F : (Fin N → Fin n) → R := fun f => (A.submatrix id f).det * ∏ j, B (f j) j with hF
  
  have hR : ∀ Q : Subsets N n, (A.submatrix id (enum Q)).det * (B.submatrix (enum Q) id).det =
      ∑ σ : Perm (Fin N), F (enum Q ∘ σ) := by
    intro Q
    rw [det_apply' (B.submatrix (enum Q) id), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1 : A.submatrix id (enum Q ∘ σ) = (A.submatrix id (enum Q)).submatrix id σ := by
      ext i j; simp
    simp only [hF, h1, det_permute', submatrix_apply, id, Function.comp]
    ring
  rw [det_mul_eq_sum_fun, Finset.sum_congr rfl (fun Q _ => hR Q), ← Finset.sum_product']
  
  rw [← Finset.sum_filter_of_ne (p := Function.Injective) (fun f _ hf => by
    by_contra hinj
    exact hf (by simp [det_submatrix_eq_zero_of_not_injective A hinj]))]
  symm
  refine Finset.sum_bij (fun p _ => enum p.1 ∘ p.2) ?_ ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (enum_injective p.1).comp p.2.injective
  · intro p _ q _ hpq
    have hQ : p.1 = q.1 := by
      apply Subtype.ext
      have := congrArg Set.range hpq
      simp only [Set.range_comp, Equiv.range_eq_univ, Set.image_univ] at this
      rw [range_enum, range_enum] at this
      exact_mod_cast this
    obtain ⟨Qp, σp⟩ := p
    obtain ⟨Qq, σq⟩ := q
    simp only at hQ
    subst hQ
    simp only [Prod.mk.injEq, true_and]
    ext i
    exact congrArg Fin.val (enum_injective Qp (congrFun hpq i))
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hcard : (Finset.univ.image f).card = N := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    set Q : Subsets N n := ⟨Finset.univ.image f, hcard⟩ with hQ
    have hmem : ∀ j, f j ∈ Q.1 := fun j => Finset.mem_image_of_mem f (Finset.mem_univ j)
    let τ : Fin N → Fin N := fun j => (Q.1.orderIsoOfFin Q.2).symm ⟨f j, hmem j⟩
    have hτ : ∀ j, enum Q (τ j) = f j := by
      intro j
      simp only [enum, τ]
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    have hτinj : Function.Injective τ := by
      intro a b hab
      apply hf
      rw [← hτ a, ← hτ b, hab]
    let σ : Perm (Fin N) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτinj)
    refine ⟨(Q, σ), Finset.mem_univ _, ?_⟩
    funext j
    exact hτ j
  · intro p _
    rfl

end Logs23
end

section
-- Logs23.GenVandermonde
namespace Logs23

open Matrix Finset Polynomial

theorem List.signVariations_le_length_filter (l : List ℝ) :
    l.signVariations ≤ (l.filter (· ≠ 0)).length - 1 := by
  unfold List.signVariations
  apply Nat.sub_le_sub_right
  refine ((List.destutter_sublist _ _).length_le).trans (le_of_eq ?_)
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp [sign_eq_zero_iff]

theorem signVariations_le_of_support_subset (P : ℝ[X]) {s : Finset ℕ} (hs : P.support ⊆ s) :
    P.signVariations ≤ s.card - 1 := by
  refine (List.signVariations_le_length_filter _).trans (Nat.sub_le_sub_right ?_ 1)
  unfold Polynomial.coeffList
  rw [List.filter_map, List.length_map]
  set F := (List.range P.degree.succ).reverse.filter ((· ≠ 0) ∘ P.coeff) with hF
  have hnd : F.Nodup := by
    rw [hF]
    exact (List.nodup_reverse.mpr List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  apply Finset.card_le_card
  intro i hi
  rw [List.mem_toFinset, hF, List.mem_filter] at hi
  apply hs
  rw [Polynomial.mem_support_iff]
  simpa using hi.2

theorem det_genVandermonde_ne_zero {N : ℕ} {y : Fin N → ℝ} (hy : Function.Injective y) (hpos : ∀ j, 0 < y j)
    {m : Fin N → ℕ} (hm : Function.Injective m) : (Matrix.of fun k j => y j ^ m k).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hcM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  set P : ℝ[X] := ∑ k, C (c k) * X ^ (m k) with hP
  have hcoeff : ∀ k, P.coeff (m k) = c k := by
    intro k
    rw [hP, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      have : m k ≠ m b := fun h => hb (hm h).symm
      simp [this]
    · simp
  have hsupp : P.support ⊆ Finset.univ.image m := by
    intro i hi
    rw [Polynomial.mem_support_iff, hP, Polynomial.finsetSum_coeff] at hi
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    rw [Polynomial.coeff_C_mul_X_pow] at hk
    by_cases hik : i = m k
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hik.symm⟩
    · simp [hik] at hk
  have hPne : P ≠ 0 := by
    intro hP0
    apply hc
    funext k
    rw [← hcoeff k, hP0, Polynomial.coeff_zero, Pi.zero_apply]
  have heval : ∀ j, P.IsRoot (y j) := by
    intro j
    have h := congrFun hcM j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
    rw [Polynomial.IsRoot, hP, Polynomial.eval_finsetSum]
    simpa using h
  
  have hle : (Finset.univ.val.map y) ≤ P.roots := by
    rw [Multiset.le_iff_subset (Multiset.Nodup.map hy Finset.univ.nodup)]
    intro x hx
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (Polynomial.mem_roots hPne).mpr (heval j)
  have hcount : N ≤ P.roots.countP (0 < ·) := by
    calc N = (Finset.univ.val.map y).countP (0 < ·) := by
          rw [Multiset.countP_eq_card.mpr (fun x hx => by
            obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hx
            exact hpos j)]
          simp
      _ ≤ P.roots.countP (0 < ·) := Multiset.countP_le_of_le _ hle
  have hsv := signVariations_le_of_support_subset P hsupp
  have hcard : (Finset.univ.image m).card ≤ N := by
    simpa using Finset.card_image_le (s := Finset.univ) (f := m)
  have hdesc := Polynomial.roots_countP_pos_le_signVariations P
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact absurd (_root_.funext fun k => Fin.elim0 k) hc
    · exact h
  omega

theorem det_genVandermonde_ref_pos {N : ℕ} {m : Fin N → ℕ} (hm : StrictMono m) :
    0 < (Matrix.of fun k (j : Fin N) => ((2 : ℝ) ^ (j.1 + 1)) ^ m k).det := by
  set u : Fin N → ℝ := fun k => (2 : ℝ) ^ m k with hu
  have hmat : (Matrix.of fun k (j : Fin N) => ((2 : ℝ) ^ (j.1 + 1)) ^ m k) =
      Matrix.of fun k j => u k * Matrix.vandermonde u k j := by
    ext k j
    simp only [Matrix.of_apply, Matrix.vandermonde_apply, hu, ← pow_mul]
    ring_nf
  rw [hmat, Matrix.det_mul_column, Matrix.det_vandermonde]
  have hus : StrictMono u := fun a b hab => pow_lt_pow_right₀ (by norm_num) (hm hab)
  apply mul_pos
  · exact Finset.prod_pos fun k _ => by positivity
  · apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j hj
    have : i < j := Finset.mem_Ioi.mp hj
    linarith [hus this]

theorem det_genVandermonde_pos {N : ℕ} {y : Fin N → ℝ} (hy : StrictMono y) (hpos : ∀ j, 0 < y j)
    {m : Fin N → ℕ} (hm : StrictMono m) : 0 < (Matrix.of fun k j => y j ^ m k).det := by
  set y₀ : Fin N → ℝ := fun j => (2 : ℝ) ^ (j.1 + 1) with hy₀
  have hy₀s : StrictMono y₀ := fun a b hab => pow_lt_pow_right₀ (by norm_num) (by simpa using hab)
  set z : ℝ → Fin N → ℝ := fun t j => (1 - t) * y₀ j + t * y j with hz
  set g : ℝ → ℝ := fun t => (Matrix.of fun k j => z t j ^ m k).det with hg
  have hzs : ∀ t ∈ Set.Icc (0 : ℝ) 1, StrictMono (z t) ∧ ∀ j, 0 < z t j := by
    intro t ht
    obtain ⟨h0, h1⟩ := ht
    refine ⟨fun a b hab => ?_, fun j => ?_⟩
    · have ha := hy₀s hab
      have hb := hy hab
      simp only [hz]
      rcases eq_or_lt_of_le h0 with rfl | h0'
      · simpa using ha
      · nlinarith
    · have : 0 < y₀ j := by positivity
      simp only [hz]
      rcases eq_or_lt_of_le h1 with rfl | h1'
      · simpa using hpos j
      · nlinarith [hpos j]
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := fun t ht =>
    det_genVandermonde_ne_zero (hzs t ht).1.injective (hzs t ht).2 hm.injective
  have hcont : Continuous g := by
    apply Continuous.matrix_det
    refine continuous_pi fun k => continuous_pi fun j => ?_
    simp only [hz, Matrix.of_apply]
    fun_prop
  have hg0 : 0 < g 0 := by
    simpa [hg, hz] using det_genVandermonde_ref_pos hm
  have hg1 : g 1 = (Matrix.of fun k j => y j ^ m k).det := by simp [hg, hz]
  rw [← hg1]
  by_contra hneg
  rw [not_lt] at hneg
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hcont.continuousOn ⟨hneg, hg0.le⟩
  exact hne t ht hgt

end Logs23
end

section
-- Logs23.ExpKernel
namespace Logs23

open Matrix Finset Filter Topology Equiv
open scoped Nat

noncomputable section

def vprod {N : ℕ} (v : Fin N → ℝ) : ℝ := ∏ i : Fin N, ∏ j ∈ Ioi i, (v j - v i)

def tri (N : ℕ) : ℕ := ∑ k : Fin N, (k : ℕ)

def esum {N n : ℕ} (Q : Subsets N n) : ℕ := ∑ k, (enum Q k : ℕ)

theorem val_le_of_strictMono {N n : ℕ} {f : Fin N → Fin n} (hf : StrictMono f) (k : Fin N) :
    (k : ℕ) ≤ f k := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
    have : ((f ⟨k, by omega⟩ : Fin n) : ℕ) < f ⟨k + 1, hk⟩ := h2
    simp only at h1 ⊢
    omega

theorem tri_le_esum {N n : ℕ} (Q : Subsets N n) : tri N ≤ esum Q :=
  Finset.sum_le_sum fun k _ => val_le_of_strictMono (Q.1.orderEmbOfFin Q.2).strictMono k

theorem sign_mul_det_genVandermonde_pos {N : ℕ} {y : Fin N → ℝ} (hy : Function.Injective y)
    (hpos : ∀ j, 0 < y j) {e : Fin N → ℕ} (he : StrictMono e) :
    0 < ((Perm.sign (Tuple.sort y) : ℤ) : ℝ) * (Matrix.of fun k j => y j ^ e k).det := by
  set σ := Tuple.sort y
  have hmono : StrictMono (y ∘ σ) :=
    (Tuple.monotone_sort y).strictMono_of_injective (hy.comp σ.injective)
  have h := det_genVandermonde_pos hmono (fun j => hpos (σ j)) he
  have hsub : (Matrix.of fun k j => (y ∘ σ) j ^ e k) = (Matrix.of fun k j => y j ^ e k).submatrix id σ := by
    ext k j; simp
  rw [hsub, det_permute'] at h
  simpa using h

def Atr {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) : Matrix (Fin N) (Fin n) ℝ := Matrix.of fun i m => μ i ^ (m : ℕ) / (m : ℕ)!

def Btr {N : ℕ} (ζ : Fin N → ℝ) (x : ℝ) (n : ℕ) : Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun m j => (x * ζ j) ^ (m : ℕ)

def Ek {N : ℕ} (μ ζ : Fin N → ℝ) (x : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => Real.exp (μ i * (x * ζ j))

theorem tendsto_Atr_mul_Btr {N : ℕ} (μ ζ : Fin N → ℝ) (x : ℝ) :
    Tendsto (fun n => Atr μ n * Btr ζ x n) atTop (𝓝 (Ek μ ζ x)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hs : HasSum (fun m : ℕ => (μ i * (x * ζ j)) ^ m / (m)!) (Real.exp (μ i * (x * ζ j))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h := hs.tendsto_sum_nat
  refine h.congr fun n => ?_
  simp only [Matrix.mul_apply, Atr, Btr, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun m => μ i ^ m / (m)! * (x * ζ j) ^ m) n]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_pow]; ring

theorem tendsto_det {N : ℕ} (μ ζ : Fin N → ℝ) (x : ℝ) :
    Tendsto (fun n => (Atr μ n * Btr ζ x n).det) atTop (𝓝 (Ek μ ζ x).det) :=
  ((continuous_id.matrix_det).tendsto _).comp (tendsto_Atr_mul_Btr μ ζ x)

def term {N n : ℕ} (μ ζ : Fin N → ℝ) (x : ℝ) (Q : Subsets N n) : ℝ :=
  ((Atr μ n).submatrix id (enum Q)).det * ((Btr ζ x n).submatrix (enum Q) id).det

theorem term_eq {N n : ℕ} (μ ζ : Fin N → ℝ) (x : ℝ) (Q : Subsets N n) :
    term μ ζ x Q = (∏ k, (1 / ((enum Q k : ℕ)! : ℝ))) * x ^ esum Q *
      ((Matrix.of fun k i => μ i ^ (enum Q k : ℕ)).det * (Matrix.of fun k j => ζ j ^ (enum Q k : ℕ)).det) := by
  have hA : (Atr μ n).submatrix id (enum Q) =
      Matrix.of fun i k => (1 / ((enum Q k : ℕ)! : ℝ)) * (Matrix.of fun k i => μ i ^ (enum Q k : ℕ))ᵀ i k := by
    ext i k; simp [Atr, div_eq_inv_mul]
  have hB : (Btr ζ x n).submatrix (enum Q) id =
      Matrix.of fun k j => x ^ (enum Q k : ℕ) * (Matrix.of fun k j => ζ j ^ (enum Q k : ℕ)) k j := by
    ext k j; simp [Btr, mul_pow]
  rw [term, hA, hB, det_mul_row, det_mul_column, det_transpose, esum, Finset.prod_pow_eq_pow_sum]
  ring

theorem eps_mul_term_nonneg {N n : ℕ} {μ ζ : Fin N → ℝ} (hμ : Function.Injective μ) (hμp : ∀ i, 0 < μ i)
    (hζ : Function.Injective ζ) (hζp : ∀ j, 0 < ζ j) {x : ℝ} (hx : 0 ≤ x) (Q : Subsets N n) :
    0 ≤ ((Perm.sign (Tuple.sort μ) : ℤ) : ℝ) * ((Perm.sign (Tuple.sort ζ) : ℤ) : ℝ) * term μ ζ x Q := by
  have he : StrictMono (fun k => (enum Q k : ℕ)) := fun a b hab =>
    (Q.1.orderEmbOfFin Q.2).strictMono hab
  have h1 := sign_mul_det_genVandermonde_pos hμ hμp he
  have h2 := sign_mul_det_genVandermonde_pos hζ hζp he
  have h3 : 0 ≤ (∏ k, (1 / ((enum Q k : ℕ)! : ℝ))) * x ^ esum Q :=
    mul_nonneg (Finset.prod_nonneg fun k _ => by positivity) (pow_nonneg hx _)
  rw [term_eq]
  have : ((Perm.sign (Tuple.sort μ) : ℤ) : ℝ) * ((Perm.sign (Tuple.sort ζ) : ℤ) : ℝ) *
      ((∏ k, (1 / ((enum Q k : ℕ)! : ℝ))) * x ^ esum Q *
        ((Matrix.of fun k i => μ i ^ (enum Q k : ℕ)).det * (Matrix.of fun k j => ζ j ^ (enum Q k : ℕ)).det)) =
      ((∏ k, (1 / ((enum Q k : ℕ)! : ℝ))) * x ^ esum Q) *
        ((((Perm.sign (Tuple.sort μ) : ℤ) : ℝ) * (Matrix.of fun k i => μ i ^ (enum Q k : ℕ)).det) *
          (((Perm.sign (Tuple.sort ζ) : ℤ) : ℝ) * (Matrix.of fun k j => ζ j ^ (enum Q k : ℕ)).det)) := by ring
  rw [this]
  exact mul_nonneg h3 (mul_pos h1 h2).le

theorem term_scale {N n : ℕ} (μ ζ : Fin N → ℝ) (x : ℝ) (Q : Subsets N n) :
    term μ ζ x Q = x ^ esum Q * term μ ζ 1 Q := by
  rw [term_eq, term_eq, one_pow]; ring

def Q₀ {N n : ℕ} (h : N ≤ n) : Subsets N n :=
  ⟨Finset.univ.map (Fin.castLEEmb h), by simp⟩

theorem enum_Q₀ {N n : ℕ} (h : N ≤ n) (k : Fin N) : enum (Q₀ h) k = Fin.castLE h k := by
  have := Finset.orderEmbOfFin_unique (Q₀ h).2 (f := Fin.castLE h)
    (fun k => by simp [Q₀]) (Fin.strictMono_castLE h)
  exact (congrFun this k).symm

theorem vprod_eq_det {N : ℕ} (v : Fin N → ℝ) : (Matrix.of fun (k : Fin N) j => v j ^ (k : ℕ)).det = vprod v := by
  rw [vprod, ← Matrix.det_vandermonde, ← det_transpose]
  rfl

theorem term_Q₀ {N n : ℕ} (h : N ≤ n) (μ ζ : Fin N → ℝ) :
    term μ ζ 1 (Q₀ h) = (∏ k : Fin N, (1 / ((k : ℕ)! : ℝ))) * (vprod μ * vprod ζ) := by
  rw [term_eq]
  simp only [enum_Q₀, Fin.val_castLE, one_pow, mul_one]
  rw [vprod_eq_det ζ, ← vprod_eq_det μ]

theorem eps_det_trunc {N n : ℕ} (μ ζ : Fin N → ℝ) (x : ℝ) (ε : ℝ) :
    ε * (Atr μ n * Btr ζ x n).det = ∑ Q : Subsets N n, ε * term μ ζ x Q := by
  rw [det_mul_eq_sum_subsets, Finset.mul_sum]; rfl

variable {N : ℕ} {μ ζ : Fin N → ℝ}

theorem eps_det_Ek_ge (hμ : Function.Injective μ) (hμp : ∀ i, 0 < μ i) (hζ : Function.Injective ζ)
    (hζp : ∀ j, 0 < ζ j) :
    (∏ k : Fin N, (1 / ((k : ℕ)! : ℝ))) * |vprod μ * vprod ζ| ≤
      ((Perm.sign (Tuple.sort μ) : ℤ) : ℝ) * ((Perm.sign (Tuple.sort ζ) : ℤ) : ℝ) * (Ek μ ζ 1).det := by
  set ε := ((Perm.sign (Tuple.sort μ) : ℤ) : ℝ) * ((Perm.sign (Tuple.sort ζ) : ℤ) : ℝ) with hε
  have hεabs : |ε| = 1 := by
    rw [hε, abs_mul]
    rcases Int.units_eq_one_or (Perm.sign (Tuple.sort μ)) with h | h <;>
    rcases Int.units_eq_one_or (Perm.sign (Tuple.sort ζ)) with h' | h' <;> simp [h, h']
  have hlim := (tendsto_det μ ζ 1).const_mul ε
  refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
  rw [eps_det_trunc]
  have hQ₀ := Finset.single_le_sum (f := fun Q => ε * term μ ζ 1 Q)
    (fun Q _ => eps_mul_term_nonneg hμ hμp hζ hζp zero_le_one Q) (Finset.mem_univ (Q₀ hn))
  refine le_trans (le_of_eq ?_) hQ₀
  have hpos : 0 ≤ ε * term μ ζ 1 (Q₀ hn) := eps_mul_term_nonneg hμ hμp hζ hζp zero_le_one _
  set c : ℝ := ∏ k : Fin N, (1 / ((k : ℕ)! : ℝ)) with hc
  have hc0 : 0 ≤ c := Finset.prod_nonneg fun k _ => by positivity
  have ht : term μ ζ 1 (Q₀ hn) = c * (vprod μ * vprod ζ) := term_Q₀ hn μ ζ
  calc c * |vprod μ * vprod ζ| = |ε| * (|c| * |vprod μ * vprod ζ|) := by
        rw [hεabs, abs_of_nonneg hc0, one_mul]
    _ = |ε * term μ ζ 1 (Q₀ hn)| := by rw [ht, abs_mul ε (c * _), abs_mul c]
    _ = ε * term μ ζ 1 (Q₀ hn) := abs_of_nonneg hpos

theorem abs_det_Ek_ge (hμ : Function.Injective μ) (hμp : ∀ i, 0 < μ i) (hζ : Function.Injective ζ)
    (hζp : ∀ j, 0 < ζ j) :
    (∏ k : Fin N, (1 / ((k : ℕ)! : ℝ))) * |vprod μ * vprod ζ| ≤ |(Ek μ ζ 1).det| := by
  refine (eps_det_Ek_ge hμ hμp hζ hζp).trans ?_
  refine (le_abs_self _).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul]
  rcases Int.units_eq_one_or (Perm.sign (Tuple.sort μ)) with h | h <;>
  rcases Int.units_eq_one_or (Perm.sign (Tuple.sort ζ)) with h' | h' <;> simp [h, h']

theorem abs_det_Ek_le (hμ : Function.Injective μ) (hμp : ∀ i, 0 < μ i) (hζ : Function.Injective ζ)
    (hζp : ∀ j, 0 < ζ j) {x : ℝ} (hx : 1 ≤ x) :
    |(Ek μ ζ 1).det| ≤ (x ^ tri N)⁻¹ * |(Ek μ ζ x).det| := by
  set ε := ((Perm.sign (Tuple.sort μ) : ℤ) : ℝ) * ((Perm.sign (Tuple.sort ζ) : ℤ) : ℝ) with hε
  have hεabs : |ε| = 1 := by
    rw [hε, abs_mul]
    rcases Int.units_eq_one_or (Perm.sign (Tuple.sort μ)) with h | h <;>
    rcases Int.units_eq_one_or (Perm.sign (Tuple.sort ζ)) with h' | h' <;> simp [h, h']
  have hx0 : 0 < x := by linarith
  
  have hfin : ∀ n, ε * (Atr μ n * Btr ζ 1 n).det ≤ (x ^ tri N)⁻¹ * (ε * (Atr μ n * Btr ζ x n).det) := by
    intro n
    rw [eps_det_trunc, eps_det_trunc, Finset.mul_sum]
    refine Finset.sum_le_sum fun Q _ => ?_
    have hnn := eps_mul_term_nonneg hμ hμp hζ hζp zero_le_one Q
    rw [term_scale μ ζ x Q]
    have hpow : x ^ tri N ≤ x ^ esum Q := pow_le_pow_right₀ hx (tri_le_esum Q)
    have hpos : 0 < x ^ tri N := by positivity
    calc ε * term μ ζ 1 Q = (x ^ tri N)⁻¹ * (x ^ tri N * (ε * term μ ζ 1 Q)) := by
          field_simp
      _ ≤ (x ^ tri N)⁻¹ * (x ^ esum Q * (ε * term μ ζ 1 Q)) := by
          gcongr
      _ = (x ^ tri N)⁻¹ * (ε * (x ^ esum Q * term μ ζ 1 Q)) := by ring
  have hlim1 := (tendsto_det μ ζ 1).const_mul ε
  have hlimx := ((tendsto_det μ ζ x).const_mul ε).const_mul (x ^ tri N)⁻¹
  have hle := le_of_tendsto_of_tendsto' hlim1 hlimx hfin
  have hnn : 0 ≤ ε * (Ek μ ζ 1).det :=
    le_trans (mul_nonneg (Finset.prod_nonneg fun k _ => by positivity) (abs_nonneg _))
      (eps_det_Ek_ge hμ hμp hζ hζp)
  calc |(Ek μ ζ 1).det| = ε * (Ek μ ζ 1).det := by
        rw [← abs_of_nonneg hnn, abs_mul, hεabs, one_mul]
    _ ≤ (x ^ tri N)⁻¹ * (ε * (Ek μ ζ x).det) := hle
    _ ≤ (x ^ tri N)⁻¹ * |(Ek μ ζ x).det| := by
        gcongr
        calc ε * (Ek μ ζ x).det ≤ |ε * (Ek μ ζ x).det| := le_abs_self _
          _ = |(Ek μ ζ x).det| := by rw [abs_mul, hεabs, one_mul]

end

end Logs23
end

section
-- Logs23.Confluence
namespace Logs23

open Matrix Finset Filter Topology

open scoped Nat

noncomputable section

variable {L K : ℕ}

abbrev pr (i : Fin (L * (K + 1))) : Fin L × Fin (K + 1) := finProdFinEquiv.symm i

theorem val_eq_pr (i : Fin (L * (K + 1))) : (i : ℕ) = ((pr i).2 : ℕ) + (K + 1) * ((pr i).1 : ℕ) := by
  conv_lhs => rw [← finProdFinEquiv.apply_symm_apply i]
  rfl

def lam (l : Fin L) : ℝ := ((l : ℕ) + 1 : ℝ) * Real.log 2

def muh (h : ℝ) (i : Fin (L * (K + 1))) : ℝ := lam (pr i).1 + ((pr i).2 : ℕ) * h

def sig (L K : ℕ) : ℕ := ∑ i : Fin (L * (K + 1)), ((pr i).2 : ℕ)

def Dc (ζ : Fin (L * (K + 1)) → ℝ) (x : ℝ) : ℝ :=
  (Matrix.of fun i j => (x * ζ j) ^ ((pr i).2 : ℕ) * Real.exp (lam (pr i).1 * (x * ζ j))).det

def wh (h z : ℝ) : ℝ := (Real.exp (h * z) - 1) / h

def Wd (ζ : Fin (L * (K + 1)) → ℝ) (h x : ℝ) : ℝ :=
  (Matrix.of fun i j => Real.exp (lam (pr i).1 * (x * ζ j)) * wh h (x * ζ j) ^ ((pr i).2 : ℕ)).det

theorem lt_cases {i j : Fin (L * (K + 1))} (hij : i < j) :
    (pr i).1 < (pr j).1 ∨ ((pr i).1 = (pr j).1 ∧ (pr i).2 < (pr j).2) := by
  have hi := val_eq_pr i
  have hj := val_eq_pr j
  have hlt : (i : ℕ) < j := hij
  have hki := (pr i).2.2
  have hkj := (pr j).2.2
  rcases lt_trichotomy ((pr i).1 : ℕ) ((pr j).1 : ℕ) with h | h | h
  · exact Or.inl (Fin.lt_def.mpr h)
  · right
    refine ⟨Fin.ext h, Fin.lt_def.mpr ?_⟩
    rw [h] at hi
    omega
  · exfalso
    have : (K + 1) * ((pr j).1 : ℕ) + (K + 1) ≤ (K + 1) * ((pr i).1 : ℕ) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
    omega

def Um (h : ℝ) : Matrix (Fin (L * (K + 1))) (Fin (L * (K + 1))) ℝ := fun i i' =>
  if (pr i').1 = (pr i).1 ∧ (pr i').2 ≤ (pr i).2 then
    (((pr i).2 : ℕ).choose ((pr i').2 : ℕ) : ℝ) * h ^ ((pr i').2 : ℕ) else 0

theorem Um_lowerTriangular (h : ℝ) : (Um (L := L) (K := K) h).IsLowerTriangular := by
  intro i i' hii'
  have h' : i < i' := hii'
  simp only [Um]
  rw [ite_eq_right]
  rintro ⟨hl, hk⟩
  rcases lt_cases h' with h1 | ⟨_, h2⟩
  · exact (lt_irrefl _) (hl ▸ h1)
  · exact (not_lt.mpr hk) h2

theorem det_Um (h : ℝ) : (Um (L := L) (K := K) h).det = h ^ sig L K := by
  rw [Matrix.det_of_isLowerTriangular _ (Um_lowerTriangular h), sig, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Um]

theorem sum_row (h z : ℝ) (hh : h ≠ 0) (i : Fin (L * (K + 1))) :
    ∑ i', Um h i i' * (Real.exp (lam (pr i').1 * z) * wh h z ^ ((pr i').2 : ℕ)) =
      Real.exp (muh h i * z) := by
  set q := (pr i).2 with hq
  set E := Real.exp (lam (pr i).1 * z) with hE
  
  have h1 : ∑ i', Um h i i' * (Real.exp (lam (pr i').1 * z) * wh h z ^ ((pr i').2 : ℕ)) =
      ∑ ι : Fin (K + 1), (if ι ≤ q then ((q : ℕ).choose (ι : ℕ) : ℝ) * h ^ (ι : ℕ) else 0) *
        (E * wh h z ^ (ι : ℕ)) := by
    rw [← (finProdFinEquiv).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single (pr i).1]
    · refine Finset.sum_congr rfl fun ι _ => ?_
      simp only [Um, pr, Equiv.symm_apply_apply, true_and, hq, hE]
    · intro l _ hl
      refine Finset.sum_eq_zero fun ι _ => ?_
      simp only [Um, pr, Equiv.symm_apply_apply]
      rw [ite_eq_right (fun h' => hl h'.1), zero_mul]
    · simp
  have hqK : (q : ℕ) < K + 1 := q.2
  have h2 : ∑ ι : Fin (K + 1), (if ι ≤ q then ((q : ℕ).choose (ι : ℕ) : ℝ) * h ^ (ι : ℕ) else 0) *
        (E * wh h z ^ (ι : ℕ)) =
      ∑ m ∈ Finset.range (K + 1), (if m ≤ (q : ℕ) then ((q : ℕ).choose m : ℝ) * h ^ m else 0) *
        (E * wh h z ^ m) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => (if m ≤ (q : ℕ) then ((q : ℕ).choose m : ℝ) * h ^ m else 0) *
        (E * wh h z ^ m)) (K + 1)]
    refine Finset.sum_congr rfl fun ι _ => ?_
    simp only [Fin.le_def]
  have h3 : ∑ m ∈ Finset.range (K + 1), (if m ≤ (q : ℕ) then ((q : ℕ).choose m : ℝ) * h ^ m else 0) *
        (E * wh h z ^ m) =
      E * ∑ m ∈ Finset.range ((q : ℕ) + 1), (h * wh h z) ^ m * 1 ^ ((q : ℕ) - m) * ((q : ℕ).choose m : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico _ (show (q : ℕ) + 1 ≤ K + 1 by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico ((q : ℕ) + 1) (K + 1)) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [ite_eq_right (by omega), zero_mul]), add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [ite_eq_left (by omega), one_pow, mul_one, mul_pow]
    ring
  rw [h1, h2, h3, ← add_pow]
  have hw : h * wh h z + 1 = Real.exp (h * z) := by
    simp only [wh]; field_simp; ring
  rw [hw, ← Real.exp_nat_mul, hE, ← Real.exp_add, muh]
  congr 1
  rw [hq]
  ring

theorem conf_factor (ζ : Fin (L * (K + 1)) → ℝ) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    (Ek (muh h) ζ x).det = h ^ sig L K * Wd ζ h x := by
  have hmat : Ek (muh h) ζ x = Um h * Matrix.of fun i j =>
      Real.exp (lam (pr i).1 * (x * ζ j)) * wh h (x * ζ j) ^ ((pr i).2 : ℕ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Ek]
    exact (sum_row h (x * ζ j) hh i).symm
  rw [hmat, Matrix.det_mul, det_Um, Wd]

theorem tendsto_wh (z : ℝ) : Tendsto (fun h => wh h z) (𝓝[≠] 0) (𝓝 z) := by
  have hd : HasDerivAt (fun t => Real.exp (t * z)) z 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const z).exp
    simpa using this
  have := hd.tendsto_slope_zero
  refine this.congr' (Eventually.of_forall fun t => ?_)
  simp [wh, smul_eq_mul, div_eq_inv_mul]

theorem tendsto_Wd (ζ : Fin (L * (K + 1)) → ℝ) (x : ℝ) :
    Tendsto (fun h => Wd ζ h x) (𝓝[≠] 0) (𝓝 (Dc ζ x)) := by
  have hmat : Tendsto (fun h => (Matrix.of fun i j =>
      Real.exp (lam (pr i).1 * (x * ζ j)) * wh h (x * ζ j) ^ ((pr i).2 : ℕ) :
        Matrix (Fin (L * (K + 1))) (Fin (L * (K + 1))) ℝ)) (𝓝[≠] 0)
      (𝓝 (Matrix.of fun i j => (x * ζ j) ^ ((pr i).2 : ℕ) * Real.exp (lam (pr i).1 * (x * ζ j)))) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [Matrix.of_apply]
    rw [mul_comm ((x * ζ j) ^ _)]
    exact tendsto_const_nhds.mul ((tendsto_wh (x * ζ j)).pow _)
  exact ((continuous_id.matrix_det).tendsto _).comp hmat

theorem muh_sub_of_lt {h : ℝ} (hh : 0 ≤ h) {i j : Fin (L * (K + 1))} (hij : i < j) :
    ((pr i).1 = (pr j).1 → h ≤ muh h j - muh h i) ∧
      ((pr i).1 ≠ (pr j).1 → Real.log 2 - K * h ≤ muh h j - muh h i) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkj : ((pr j).2 : ℕ) ≤ K := Nat.lt_succ_iff.mp (pr j).2.2
  have hki : ((pr i).2 : ℕ) ≤ K := Nat.lt_succ_iff.mp (pr i).2.2
  rcases lt_cases hij with h1 | ⟨h1, h2⟩
  · refine ⟨fun h' => absurd h' (ne_of_lt h1), fun _ => ?_⟩
    have hl : ((pr i).1 : ℕ) + 1 ≤ (pr j).1 := h1
    have hlr : ((pr i).1 : ℝ) + 1 ≤ (pr j).1 := by exact_mod_cast hl
    have hkr : (((pr j).2 : ℕ) : ℝ) ≥ 0 := by positivity
    have hkir : (((pr i).2 : ℕ) : ℝ) ≤ K := by exact_mod_cast hki
    simp only [muh, lam]
    nlinarith
  · refine ⟨fun _ => ?_, fun h' => absurd h1 h'⟩
    have hk : ((pr i).2 : ℕ) + 1 ≤ (pr j).2 := h2
    have hkr : (((pr i).2 : ℕ) : ℝ) + 1 ≤ ((pr j).2 : ℕ) := by exact_mod_cast hk
    simp only [muh, lam, h1]
    nlinarith

theorem muh_strictMono {h : ℝ} (hh : 0 < h) (hK : K * h < Real.log 2) :
    StrictMono (muh (L := L) (K := K) h) := by
  intro i j hij
  obtain ⟨h1, h2⟩ := muh_sub_of_lt hh.le hij
  by_cases hb : (pr i).1 = (pr j).1
  · linarith [h1 hb]
  · linarith [h2 hb]

theorem muh_pos {h : ℝ} (hh : 0 ≤ h) (i : Fin (L * (K + 1))) : 0 < muh (L := L) (K := K) h i := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [muh, lam]
  positivity

theorem card_same_le (j : Fin (L * (K + 1))) :
    ((Finset.Iio j).filter (fun i => (pr i).1 = (pr j).1)).card ≤ ((pr j).2 : ℕ) := by
  have : ((Finset.Iio j).filter (fun i => (pr i).1 = (pr j).1)).card ≤
      (Finset.Iio (pr j).2).card := by
    refine Finset.card_le_card_of_injOn (fun i => (pr i).2) (fun i hi => ?_) (fun a ha b hb hab => ?_)
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Iio] at hi
      rcases lt_cases hi.1 with h1 | ⟨_, h2⟩
      · exact absurd hi.2 (ne_of_lt h1)
      · simpa using h2
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Iio] at ha hb
      have hpa : pr a = pr b := Prod.ext (ha.2.trans hb.2.symm) hab
      exact finProdFinEquiv.symm.injective hpa
  simpa using this

theorem prod_Iio_eq_prod_Ioi {N : ℕ} (f : Fin N → Fin N → ℝ) :
    ∏ i : Fin N, ∏ j ∈ Ioi i, f i j = ∏ j : Fin N, ∏ i ∈ Iio j, f i j := by
  rw [show (∏ i : Fin N, ∏ j ∈ Ioi i, f i j) = ∏ i : Fin N, ∏ j : Fin N, if i < j then f i j else 1 from
    Finset.prod_congr rfl fun i _ => by rw [← Finset.prod_filter]; congr 1; ext j; simp]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_filter]; congr 1; ext i; simp

theorem vprod_muh_ge {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hK : K * h ≤ Real.log 2 / 2) :
    h ^ sig L K * (Real.log 2 / 2) ^ tri (L * (K + 1)) ≤ vprod (muh (L := L) (K := K) h) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  set c := Real.log 2 / 2 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by linarith
  rw [vprod, prod_Iio_eq_prod_Ioi, sig, tri, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => ?_
  
  set A := (Finset.Iio j).filter (fun i => (pr i).1 = (pr j).1) with hA
  set B := (Finset.Iio j).filter (fun i => ¬ (pr i).1 = (pr j).1) with hB
  have hfac : ∀ i ∈ Finset.Iio j,
      (if (pr i).1 = (pr j).1 then h else c) ≤ muh h j - muh h i := by
    intro i hi
    obtain ⟨hs, hx⟩ := muh_sub_of_lt hh.le (Finset.mem_Iio.mp hi)
    by_cases hb : (pr i).1 = (pr j).1
    · rw [ite_eq_left hb]; exact hs hb
    · rw [ite_eq_right hb]; have := hx hb; linarith
  have hprod : h ^ A.card * c ^ B.card ≤ ∏ i ∈ Finset.Iio j, (muh h j - muh h i) := by
    calc h ^ A.card * c ^ B.card = ∏ i ∈ Finset.Iio j, (if (pr i).1 = (pr j).1 then h else c) := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      _ ≤ ∏ i ∈ Finset.Iio j, (muh h j - muh h i) :=
          Finset.prod_le_prod₀ (fun i _ => by split_ifs <;> positivity) hfac
  have hAc : A.card ≤ ((pr j).2 : ℕ) := card_same_le j
  have hBc : B.card ≤ (j : ℕ) := by
    calc B.card ≤ (Finset.Iio j).card := Finset.card_filter_le _ _
      _ = j := Fin.card_Iio j
  calc h ^ ((pr j).2 : ℕ) * c ^ (j : ℕ) ≤ h ^ A.card * c ^ B.card := by
        apply mul_le_mul (pow_le_pow_of_le_one hh.le h1 hAc) (pow_le_pow_of_le_one hc0.le hc1 hBc)
          (by positivity) (by positivity)
    _ ≤ _ := hprod

theorem eventually_small : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h ≤ 1 ∧ (K : ℝ) * h ≤ Real.log 2 / 2 := by
  have hlog : 0 < Real.log 2 / 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < min 1 ((Real.log 2 / 2) / (K + 1)) :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by positivity))
  filter_upwards [h1, h2] with h ha hb
  refine ⟨ha, le_of_lt (lt_of_lt_of_le hb (min_le_left _ _)), ?_⟩
  have hb' : h < (Real.log 2 / 2) / (K + 1) := lt_of_lt_of_le hb (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at hb'
  nlinarith

theorem tendsto_Wd_right (ζ : Fin (L * (K + 1)) → ℝ) (x : ℝ) :
    Tendsto (fun h => Wd ζ h x) (𝓝[>] 0) (𝓝 (Dc ζ x)) :=
  (tendsto_Wd ζ x).mono_left (nhdsGT_le_nhdsNE 0)

variable {ζ : Fin (L * (K + 1)) → ℝ}

theorem abs_Dc_ge (hζ : Function.Injective ζ) (hζp : ∀ j, 0 < ζ j) :
    (∏ k : Fin (L * (K + 1)), (1 / ((k : ℕ)! : ℝ))) * (Real.log 2 / 2) ^ tri (L * (K + 1)) * |vprod ζ| ≤
      |Dc ζ 1| := by
  refine ge_of_tendsto (tendsto_Wd_right ζ 1).abs ?_
  filter_upwards [eventually_small (K := K)] with h ⟨hh, h1, hK⟩
  have hlog : Real.log 2 / 2 ≤ Real.log 2 := by have := Real.log_pos (by norm_num : (1:ℝ) < 2); linarith
  have hmono := muh_strictMono (L := L) (K := K) hh (by nlinarith [Real.log_pos (by norm_num : (1:ℝ) < 2)])
  have hE := abs_det_Ek_ge hmono.injective (muh_pos hh.le) hζ hζp
  rw [conf_factor ζ hh.ne' 1, abs_mul (h ^ sig L K), abs_of_pos (by positivity : (0:ℝ) < h ^ sig L K)] at hE
  have hV := vprod_muh_ge (L := L) (K := K) hh h1 hK
  have hσ : (0 : ℝ) < h ^ sig L K := by positivity
  have hVpos : 0 ≤ vprod (muh (L := L) (K := K) h) := le_trans (by positivity) hV
  have hfac : (0 : ℝ) ≤ ∏ k : Fin (L * (K + 1)), (1 / ((k : ℕ)! : ℝ)) := Finset.prod_nonneg fun k _ => by positivity
  rw [abs_mul (vprod (muh h)), abs_of_nonneg hVpos] at hE
  
  have key : h ^ sig L K * ((∏ k : Fin (L * (K + 1)), (1 / ((k : ℕ)! : ℝ))) *
      (Real.log 2 / 2) ^ tri (L * (K + 1)) * |vprod ζ|) ≤ h ^ sig L K * |Wd ζ h 1| := by
    calc h ^ sig L K * ((∏ k : Fin (L * (K + 1)), (1 / ((k : ℕ)! : ℝ))) *
          (Real.log 2 / 2) ^ tri (L * (K + 1)) * |vprod ζ|)
        = (∏ k : Fin (L * (K + 1)), (1 / ((k : ℕ)! : ℝ))) *
          (h ^ sig L K * (Real.log 2 / 2) ^ tri (L * (K + 1))) * |vprod ζ| := by ring
      _ ≤ (∏ k : Fin (L * (K + 1)), (1 / ((k : ℕ)! : ℝ))) * vprod (muh h) * |vprod ζ| := by gcongr
      _ ≤ h ^ sig L K * |Wd ζ h 1| := by rw [mul_assoc]; exact hE
  exact le_of_mul_le_mul_left key hσ

theorem abs_Dc_le (hζ : Function.Injective ζ) (hζp : ∀ j, 0 < ζ j) {x : ℝ} (hx : 1 ≤ x) :
    |Dc ζ 1| ≤ (x ^ tri (L * (K + 1)))⁻¹ * |Dc ζ x| := by
  refine le_of_tendsto_of_tendsto (tendsto_Wd_right ζ 1).abs
    (((tendsto_Wd_right ζ x).abs).const_mul _) ?_
  filter_upwards [eventually_small (K := K)] with h ⟨hh, h1, hK⟩
  have hmono := muh_strictMono (L := L) (K := K) hh (by nlinarith [Real.log_pos (by norm_num : (1:ℝ) < 2)])
  have hE := abs_det_Ek_le hmono.injective (muh_pos hh.le) hζ hζp hx
  rw [conf_factor ζ hh.ne' 1, conf_factor ζ hh.ne' x, abs_mul (h ^ sig L K), abs_mul (h ^ sig L K),
    abs_of_pos (by positivity : (0:ℝ) < h ^ sig L K)] at hE
  have hσ : (0 : ℝ) < h ^ sig L K := by positivity
  have : h ^ sig L K * |Wd ζ h 1| ≤ h ^ sig L K * ((x ^ tri (L * (K + 1)))⁻¹ * |Wd ζ h x|) := by
    calc h ^ sig L K * |Wd ζ h 1| ≤ (x ^ tri (L * (K + 1)))⁻¹ * (h ^ sig L K * |Wd ζ h x|) := hE
      _ = h ^ sig L K * ((x ^ tri (L * (K + 1)))⁻¹ * |Wd ζ h x|) := by ring
  exact le_of_mul_le_mul_left this hσ

end

end Logs23
end

section
-- Logs23.Interpolation
namespace Logs23

open Matrix Finset

open scoped Nat

noncomputable section

theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {M D : ℝ} (hM : 0 ≤ M)
    (ha : ∀ i ∈ s, |a i| ≤ M) (hb : ∀ i ∈ s, |b i| ≤ M) (hd : ∀ i ∈ s, |a i - b i| ≤ D) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ s.card * M ^ (s.card - 1) * D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have ha' : ∀ i ∈ s, |a i| ≤ M := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, |b i| ≤ M := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hd' : ∀ i ∈ s, |a i - b i| ≤ D := fun i hi => hd i (Finset.mem_insert_of_mem hi)
    have hD : 0 ≤ D := le_trans (abs_nonneg _) (hd x (Finset.mem_insert_self x s))
    have hpb : |∏ i ∈ s, b i| ≤ M ^ s.card := by
      rw [Finset.abs_prod]
      calc ∏ i ∈ s, |b i| ≤ ∏ _i ∈ s, M := Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) hb'
        _ = M ^ s.card := Finset.prod_const _
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have key : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i := by ring
    rw [key]
    have h1 := ha x (Finset.mem_insert_self x s)
    have h2 := hd x (Finset.mem_insert_self x s)
    have ih' := ih ha' hb' hd'
    calc |a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i|
        ≤ |a x| * |∏ i ∈ s, a i - ∏ i ∈ s, b i| + |a x - b x| * |∏ i ∈ s, b i| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ M * (s.card * M ^ (s.card - 1) * D) + D * M ^ s.card := by
          gcongr
      _ ≤ ((s.card + 1 : ℕ) : ℝ) * M ^ (s.card + 1 - 1) * D := by
          rcases Nat.eq_zero_or_pos s.card with h0 | h0
          · rw [h0]; simp
          · have : M * M ^ (s.card - 1) = M ^ s.card := by
              rw [← pow_succ']; congr 1; omega
            rw [Nat.add_sub_cancel]
            push_cast
            have e : M * (↑s.card * M ^ (s.card - 1) * D) + D * M ^ s.card =
                (↑s.card + 1) * M ^ s.card * D := by rw [← this]; ring
            rw [e]

theorem abs_det_sub_det_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) {M D : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j, |A i j| ≤ M) (hB : ∀ i j, |B i j| ≤ M) (hd : ∀ i j, |A i j - B i j| ≤ D) :
    |A.det - B.det| ≤ N * N ! * M ^ (N - 1) * D := by
  rw [det_apply', det_apply', ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin N), |(↑↑(Equiv.Perm.sign σ) : ℝ) * ∏ i, A (σ i) i -
      (↑↑(Equiv.Perm.sign σ) : ℝ) * ∏ i, B (σ i) i| ≤ N * M ^ (N - 1) * D := by
    intro σ
    rw [← mul_sub, abs_mul]
    have hs : |((↑↑(Equiv.Perm.sign σ) : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul]
    have := abs_prod_sub_prod_le (Finset.univ : Finset (Fin N)) (fun i => A (σ i) i) (fun i => B (σ i) i) hM
      (fun i _ => hA _ _) (fun i _ => hB _ _) (fun i _ => hd _ _)
    simpa using this
  calc ∑ σ : Equiv.Perm (Fin N), |(↑↑(Equiv.Perm.sign σ) : ℝ) * ∏ i, A (σ i) i -
        (↑↑(Equiv.Perm.sign σ) : ℝ) * ∏ i, B (σ i) i|
      ≤ ∑ _σ : Equiv.Perm (Fin N), (N * M ^ (N - 1) * D : ℝ) := Finset.sum_le_sum fun σ _ => hterm σ
    _ = N * N ! * M ^ (N - 1) * D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem abs_det_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {M : ℝ} (hA : ∀ i j, |A i j| ≤ M) :
    |A.det| ≤ N ! * M ^ N := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) hA
  simpa [nsmul_eq_mul] using this

variable {L K : ℕ}

def Gt (rr ss : Fin (L * (K + 1)) → ℕ) (θ t : ℝ) : ℝ :=
  (Matrix.of fun i j => ((rr j : ℝ) + ss j * θ) ^ ((pr i).2 : ℕ) *
    Real.exp (lam (pr i).1 * ((rr j : ℝ) + ss j * θ)) * Real.exp ((((pr i).1 : ℕ) + 1 : ℝ) * ss j * t)).det

def Mint (rr ss : Fin (L * (K + 1)) → ℕ) (b₁ b₂ : ℕ) : Matrix (Fin (L * (K + 1))) (Fin (L * (K + 1))) ℤ :=
  Matrix.of fun i j => ((rr j * b₂ + ss j * b₁ : ℕ) : ℤ) ^ ((pr i).2 : ℕ) * (2 ^ rr j * 3 ^ ss j : ℤ) ^ (((pr i).1 : ℕ) + 1)

theorem det_Mint (rr ss : Fin (L * (K + 1)) → ℕ) (b₁ b₂ : ℕ) (hb₂ : 0 < b₂) :
    ((Mint rr ss b₁ b₂).det : ℝ) = (b₂ : ℝ) ^ sig L K *
      Gt rr ss ((b₁ : ℝ) / b₂) (-((b₁ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3) / b₂) := by
  have hb : (b₂ : ℝ) ≠ 0 := by exact_mod_cast hb₂.ne'
  have hmd := RingHom.map_det (Int.castRingHom ℝ) (Mint rr ss b₁ b₂)
  simp only [eq_intCast] at hmd
  rw [hmd]
  have hmat : (Int.castRingHom ℝ).mapMatrix (Mint rr ss b₁ b₂) = Matrix.of fun i j =>
      (b₂ : ℝ) ^ ((pr i).2 : ℕ) * (Matrix.of fun i j => ((rr j : ℝ) + ss j * ((b₁ : ℝ) / b₂)) ^ ((pr i).2 : ℕ) *
        Real.exp (lam (pr i).1 * ((rr j : ℝ) + ss j * ((b₁ : ℝ) / b₂))) *
        Real.exp ((((pr i).1 : ℕ) + 1 : ℝ) * ss j *
          (-((b₁ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3) / b₂))) i j := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Mint, Matrix.of_apply, eq_intCast, Int.cast_mul,
      Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
    push_cast
    
    have hz : ((rr j : ℝ) * b₂ + ss j * b₁) = b₂ * ((rr j : ℝ) + ss j * ((b₁ : ℝ) / b₂)) := by
      field_simp
    have he : ((2 : ℝ) ^ rr j * 3 ^ ss j) ^ (((pr i).1 : ℕ) + 1) =
        Real.exp (lam (pr i).1 * ((rr j : ℝ) + ss j * ((b₁ : ℝ) / b₂))) *
        Real.exp ((((pr i).1 : ℕ) + 1 : ℝ) * ss j * (-((b₁ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3) / b₂)) := by
      rw [← Real.exp_add, ← Real.exp_log (by positivity : (0 : ℝ) < ((2 : ℝ) ^ rr j * 3 ^ ss j) ^ (((pr i).1 : ℕ) + 1))]
      congr 1
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, lam]
      field_simp
      push_cast
      ring
    rw [hz, mul_pow, he]
    ring
  rw [hmat, det_mul_column, Finset.prod_pow_eq_pow_sum, sig, Gt]

theorem Gt_zero (rr ss : Fin (L * (K + 1)) → ℕ) (θ : ℝ) :
    Gt rr ss θ 0 = Dc (fun j => (rr j : ℝ) + ss j * θ) 1 := by
  simp [Gt, Dc]

def Xb (K : ℕ) (lmax zmax x : ℝ) : ℝ := (x * zmax) ^ K * Real.exp (lmax * x * zmax)

theorem entry_le {κ : ℕ} (hκ : κ ≤ K) {lam0 lmax z zmax x : ℝ} (hx : 1 ≤ x) (hz1 : 1 ≤ z) (hz : z ≤ zmax)
    (hl0 : 0 ≤ lam0) (hl : lam0 ≤ lmax) :
    |(x * z) ^ κ * Real.exp (lam0 * (x * z))| ≤ Xb K lmax zmax x := by
  have hxz : 1 ≤ x * z := one_le_mul_of_one_le_of_one_le hx hz1
  rw [abs_of_nonneg (by positivity), Xb]
  apply mul_le_mul
  · calc (x * z) ^ κ ≤ (x * z) ^ K := pow_le_pow_right₀ hxz hκ
      _ ≤ (x * zmax) ^ K := pow_le_pow_left₀ (by linarith) (by nlinarith) K
  · apply Real.exp_le_exp.mpr
    have : x * z ≤ x * zmax := by nlinarith
    calc lam0 * (x * z) ≤ lmax * (x * z) := by nlinarith
      _ ≤ lmax * (x * zmax) := by nlinarith [le_trans hl0 hl]
      _ = lmax * x * zmax := by ring
  · positivity
  · exact pow_nonneg (by nlinarith) K

end

end Logs23
end

section
-- Logs23.Proposition
namespace Logs23

open Matrix Finset

open scoped Nat

noncomputable section

variable {L K : ℕ}

def Tlow (N : ℕ) (ζ : Fin N → ℝ) : ℝ :=
  (∏ k : Fin N, (1 / ((k : ℕ)! : ℝ))) * (Real.log 2 / 2) ^ tri N * |vprod ζ|

theorem prop_main (rr ss : Fin (L * (K + 1)) → ℕ) (b₁ b₂ S : ℕ) (hb₂ : 0 < b₂)
    (hr : ∀ j, 1 ≤ rr j) (hs : ∀ j, ss j < S)
    (hinj : Function.Injective fun j => rr j * b₂ + ss j * b₁)
    {zmax lmax : ℝ} (hz : ∀ j, (rr j : ℝ) + ss j * ((b₁ : ℝ) / b₂) ≤ zmax)
    (hlmax : ∀ l : Fin L, lam l ≤ lmax)
    (hδ : (L : ℝ) * S * |((b₁ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3) / b₂| ≤ 1)
    {x : ℝ} (hx : 1 ≤ x)
    (hP : ((L * (K + 1) : ℕ) ! : ℝ) * Xb K lmax zmax x ^ (L * (K + 1)) / x ^ tri (L * (K + 1)) ≤
      1 / (2 * (b₂ : ℝ) ^ sig L K)) :
    (b₂ : ℝ) * Tlow (L * (K + 1)) (fun j => (rr j : ℝ) + ss j * ((b₁ : ℝ) / b₂)) /
        ((L * (K + 1) : ℕ) * ((L * (K + 1) : ℕ) ! : ℝ) * (3 * Xb K lmax zmax 1) ^ (L * (K + 1)) * (L * S)) ≤
      |(b₁ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3| := by
  set θ : ℝ := (b₁ : ℝ) / b₂ with hθ
  set ζ : Fin (L * (K + 1)) → ℝ := fun j => (rr j : ℝ) + ss j * θ with hζ
  set Λ : ℝ := (b₁ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3 with hΛ
  set δ : ℝ := -Λ / b₂ with hδdef
  have hb : (0 : ℝ) < b₂ := by exact_mod_cast hb₂
  have hθ0 : 0 ≤ θ := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  
  have hζ1 : ∀ j, 1 ≤ ζ j := fun j => by
    have : (1 : ℝ) ≤ rr j := by exact_mod_cast hr j
    simp only [hζ]; nlinarith [(Nat.cast_nonneg (ss j) : (0 : ℝ) ≤ ss j)]
  have hζp : ∀ j, 0 < ζ j := fun j => lt_of_lt_of_le one_pos (hζ1 j)
  have hζinj : Function.Injective ζ := by
    intro i j hij
    apply hinj
    have : ((rr i * b₂ + ss i * b₁ : ℕ) : ℝ) = ((rr j * b₂ + ss j * b₁ : ℕ) : ℝ) := by
      push_cast
      have h2 : (rr i : ℝ) * b₂ + ss i * b₁ = b₂ * ζ i := by simp only [hζ, hθ]; field_simp
      have h3 : (rr j : ℝ) * b₂ + ss j * b₁ = b₂ * ζ j := by simp only [hζ, hθ]; field_simp
      rw [h2, h3, hij]
    exact_mod_cast this
  have hlam0 : ∀ l : Fin L, 0 ≤ lam l := fun l => by simp only [lam]; positivity
  
  have hG0 : Gt rr ss θ 0 = Dc ζ 1 := Gt_zero rr ss θ
  have hDx : |Dc ζ x| ≤ ((L * (K + 1)) ! : ℝ) * Xb K lmax zmax x ^ (L * (K + 1)) := by
    apply abs_det_le
    intro i j
    simp only [Matrix.of_apply]
    exact entry_le (Nat.lt_succ_iff.mp (pr i).2.2) hx (hζ1 j) (hz j) (hlam0 _) (hlmax _)
  have hup : |Gt rr ss θ 0| ≤ 1 / (2 * (b₂ : ℝ) ^ sig L K) := by
    rw [hG0]
    calc |Dc ζ 1| ≤ (x ^ tri (L * (K + 1)))⁻¹ * |Dc ζ x| := abs_Dc_le hζinj hζp hx
      _ ≤ (x ^ tri (L * (K + 1)))⁻¹ * (((L * (K + 1)) ! : ℝ) * Xb K lmax zmax x ^ (L * (K + 1))) := by gcongr
      _ = ((L * (K + 1)) ! : ℝ) * Xb K lmax zmax x ^ (L * (K + 1)) / x ^ tri (L * (K + 1)) := by ring
      _ ≤ _ := hP
  
  have hdet := det_Mint rr ss b₁ b₂ hb₂
  have hsep : |Gt rr ss θ 0| ≤ |Gt rr ss θ δ - Gt rr ss θ 0| := by
    by_cases hM : (Mint rr ss b₁ b₂).det = 0
    · have : Gt rr ss θ δ = 0 := by
        have h' : (b₂ : ℝ) ^ sig L K * Gt rr ss θ δ = 0 := by
          rw [← hdet]; simp [hM]
        rcases mul_eq_zero.mp h' with h | h
        · exact absurd h (by positivity)
        · exact h
      rw [this, zero_sub, abs_neg]
    · have h1 : (1 : ℝ) ≤ |((Mint rr ss b₁ b₂).det : ℝ)| := by exact_mod_cast Int.one_le_abs hM
      rw [hdet, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (b₂ : ℝ) ^ sig L K)] at h1
      have hσ : (0 : ℝ) < (b₂ : ℝ) ^ sig L K := by positivity
      have hGd : 1 / (b₂ : ℝ) ^ sig L K ≤ |Gt rr ss θ δ| := by
        rw [div_le_iff₀ hσ]; linarith
      have : |Gt rr ss θ δ| - |Gt rr ss θ 0| ≤ |Gt rr ss θ δ - Gt rr ss θ 0| := abs_sub_abs_le_abs_sub _ _
      have h2 : 1 / (2 * (b₂ : ℝ) ^ sig L K) = (1 / (b₂ : ℝ) ^ sig L K) / 2 := by ring
      rw [h2] at hup
      linarith
  
  have hlow : Tlow (L * (K + 1)) ζ ≤ |Gt rr ss θ 0| := by
    rw [hG0, Tlow]; exact abs_Dc_ge hζinj hζp
  
  rcases Nat.eq_zero_or_pos (L * (K + 1)) with hN0 | hNpos
  · 
    have : (((L * (K + 1)) : ℕ) : ℝ) = 0 := by exact_mod_cast hN0
    rw [this, zero_mul, zero_mul, zero_mul, div_zero]
    exact abs_nonneg _
  set X1 := Xb K lmax zmax 1 with hX1
  have j0 : Fin (L * (K + 1)) := ⟨0, hNpos⟩
  have hzmax : 1 ≤ zmax := le_trans (hζ1 j0) (hz j0)
  have hX1p : 0 < X1 := by
    simp only [hX1, Xb]; exact mul_pos (pow_pos (by linarith) K) (Real.exp_pos _)
  have hentry : ∀ i j : Fin (L * (K + 1)), |ζ j ^ ((pr i).2 : ℕ) * Real.exp (lam (pr i).1 * ζ j)| ≤ X1 := by
    intro i j
    have := entry_le (Nat.lt_succ_iff.mp (pr i).2.2) le_rfl (hζ1 j) (hz j) (hlam0 (pr i).1) (hlmax (pr i).1)
    simpa using this
  have hcoef : ∀ i j : Fin (L * (K + 1)), |((((pr i).1 : ℕ) + 1 : ℝ) * ss j * δ)| ≤ (L : ℝ) * S * |δ| := by
    intro i j
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((pr i).1 : ℕ) + 1),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ss j)]
    have h1 : (((pr i).1 : ℕ) + 1 : ℝ) ≤ L := by exact_mod_cast (pr i).1.2
    have h2 : (ss j : ℝ) ≤ S := by exact_mod_cast (hs j).le
    have := abs_nonneg δ
    calc (((pr i).1 : ℕ) + 1 : ℝ) * ss j * |δ| ≤ L * ss j * |δ| := by gcongr
      _ ≤ L * S * |δ| := by gcongr
  have hδ' : (L : ℝ) * S * |δ| ≤ 1 := by
    rw [hδdef, neg_div, abs_neg]; exact hδ
  have hpert : |Gt rr ss θ δ - Gt rr ss θ 0| ≤
      ((L * (K + 1) : ℕ) : ℝ) * ((L * (K + 1)) ! : ℝ) * (3 * X1) ^ ((L * (K + 1)) - 1) * (2 * X1 * ((L : ℝ) * S * |δ|)) := by
    unfold Gt
    apply abs_det_sub_det_le
    · positivity
    · intro i j
      simp only [Matrix.of_apply]
      rw [abs_mul]
      have he : |Real.exp ((((pr i).1 : ℕ) + 1 : ℝ) * ss j * δ)| ≤ 3 := by
        rw [abs_of_pos (Real.exp_pos _)]
        calc Real.exp ((((pr i).1 : ℕ) + 1 : ℝ) * ss j * δ) ≤ Real.exp 1 :=
              Real.exp_le_exp.mpr (le_trans (le_abs_self _) ((hcoef i j).trans hδ'))
          _ ≤ 3 := Real.exp_one_lt_three.le
      calc |ζ j ^ ((pr i).2 : ℕ) * Real.exp (lam (pr i).1 * ζ j)| *
            |Real.exp ((((pr i).1 : ℕ) + 1 : ℝ) * ss j * δ)| ≤ X1 * 3 :=
            mul_le_mul (hentry i j) he (abs_nonneg _) hX1p.le
        _ = 3 * X1 := by ring
    · intro i j
      simp only [Matrix.of_apply, mul_zero, Real.exp_zero, mul_one]
      linarith [hentry i j]
    · intro i j
      simp only [Matrix.of_apply, mul_zero, Real.exp_zero, mul_one]
      rw [← mul_sub_one, abs_mul]
      have hu := Real.abs_exp_sub_one_le ((hcoef i j).trans hδ')
      calc |ζ j ^ ((pr i).2 : ℕ) * Real.exp (lam (pr i).1 * ζ j)| *
            |Real.exp ((((pr i).1 : ℕ) + 1 : ℝ) * ss j * δ) - 1|
          ≤ X1 * (2 * |(((pr i).1 : ℕ) + 1 : ℝ) * ss j * δ|) :=
            mul_le_mul (hentry i j) hu (abs_nonneg _) hX1p.le
        _ ≤ X1 * (2 * ((L : ℝ) * S * |δ|)) := by gcongr; exact hcoef i j
        _ = 2 * X1 * ((L : ℝ) * S * |δ|) := by ring
  have hpow : (3 * X1) ^ ((L * (K + 1)) - 1) * (2 * X1) ≤ (3 * X1) ^ (L * (K + 1)) := by
    have : (3 * X1) ^ (L * (K + 1)) = (3 * X1) ^ ((L * (K + 1)) - 1) * (3 * X1) := by
      rw [← pow_succ]; congr 1; omega
    rw [this]
    gcongr
    linarith
  have hchain : Tlow (L * (K + 1)) ζ ≤ ((L * (K + 1) : ℕ) : ℝ) * ((L * (K + 1)) ! : ℝ) * (3 * X1) ^ (L * (K + 1)) * ((L : ℝ) * S) * (|Λ| / b₂) := by
    have h1 := hlow.trans (hsep.trans hpert)
    have hδabs : |δ| = |Λ| / b₂ := by rw [hδdef, neg_div, abs_neg, abs_div, abs_of_pos hb]
    rw [hδabs] at h1
    calc Tlow (L * (K + 1)) ζ ≤ ((L * (K + 1) : ℕ) : ℝ) * ((L * (K + 1)) ! : ℝ) * (3 * X1) ^ ((L * (K + 1)) - 1) * (2 * X1 * ((L : ℝ) * S * (|Λ| / b₂))) := h1
      _ = ((L * (K + 1) : ℕ) : ℝ) * ((L * (K + 1)) ! : ℝ) * ((3 * X1) ^ ((L * (K + 1)) - 1) * (2 * X1)) * ((L : ℝ) * S * (|Λ| / b₂)) := by ring
      _ ≤ ((L * (K + 1) : ℕ) : ℝ) * ((L * (K + 1)) ! : ℝ) * (3 * X1) ^ (L * (K + 1)) * ((L : ℝ) * S * (|Λ| / b₂)) := by
          gcongr
      _ = ((L * (K + 1) : ℕ) : ℝ) * ((L * (K + 1)) ! : ℝ) * (3 * X1) ^ (L * (K + 1)) * ((L : ℝ) * S) * (|Λ| / b₂) := by ring
  
  have hLpos : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · rw [h, zero_mul] at hNpos; exact absurd hNpos (lt_irrefl 0)
    · exact h
  have hSpos : 0 < S := lt_of_le_of_lt (Nat.zero_le _) (hs j0)
  have hden : 0 < ((L * (K + 1) : ℕ) : ℝ) * ((L * (K + 1)) ! : ℝ) * (3 * X1) ^ (L * (K + 1)) * ((L : ℝ) * S) := by
    have : (0 : ℝ) < (L * (K + 1)) := by exact_mod_cast hNpos
    have : (0 : ℝ) < L := by exact_mod_cast hLpos
    have : (0 : ℝ) < S := by exact_mod_cast hSpos
    positivity
  rw [div_le_iff₀ hden]
  have := mul_le_mul_of_nonneg_left hchain hb.le
  calc (b₂ : ℝ) * Tlow (L * (K + 1)) ζ ≤ b₂ * (((L * (K + 1) : ℕ) : ℝ) * ((L * (K + 1)) ! : ℝ) * (3 * X1) ^ (L * (K + 1)) * ((L : ℝ) * S) * (|Λ| / b₂)) := this
    _ = |Λ| * (((L * (K + 1) : ℕ) : ℝ) * ((L * (K + 1)) ! : ℝ) * (3 * X1) ^ (L * (K + 1)) * ((L : ℝ) * S)) := by field_simp

end

end Logs23
end

section
-- Logs23.Constantes
namespace Logs23

open Finset Real

open scoped Nat

noncomputable section

theorem log_le_div50 {v : ℝ} (hv : 0 < v) : Real.log v ≤ v / 50 + 3 := by
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < v / 50)
  have h2 : Real.log v = Real.log 50 + Real.log (v / 50) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
  have h3 : Real.log 50 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    calc (50 : ℝ) < 2.7182818283 ^ 4 := by norm_num
      _ < Real.exp 1 ^ 4 := by gcongr
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  linarith

theorem log_factorial_le (n : ℕ) : Real.log (n ! : ℝ) ≤ n * Real.log n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have h1 : ((n ! : ℕ) : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow n
  calc Real.log (n ! : ℝ) ≤ Real.log ((n ^ n : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) h1
    _ = n * Real.log n := by push_cast; rw [Real.log_pow]

theorem tri_eq (N : ℕ) : (tri N : ℝ) = N * (N - 1) / 2 := by
  have h : (∑ i ∈ Finset.range N, i) * 2 = N * (N - 1) := Finset.sum_range_id_mul_two N
  have h' : tri N = ∑ i ∈ Finset.range N, i := by
    rw [tri, Fin.sum_univ_eq_sum_range (fun i => i) N]
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0; simp [tri]
  have hc : ((tri N * 2 : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by rw [h', h]
  push_cast [Nat.cast_sub (show 1 ≤ N from h0)] at hc
  linarith

theorem tri_le (N : ℕ) : (tri N : ℝ) ≤ (N : ℝ) ^ 2 := by
  rw [tri_eq]
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

theorem sig_le (L K : ℕ) : (sig L K : ℝ) ≤ (L * (K + 1) : ℕ) * K := by
  have : sig L K ≤ (L * (K + 1)) * K := by
    calc sig L K = ∑ i : Fin (L * (K + 1)), ((pr i).2 : ℕ) := rfl
      _ ≤ ∑ _i : Fin (L * (K + 1)), K := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (pr i).2.2
      _ = (L * (K + 1)) * K := by simp
  exact_mod_cast this

def Kp (ν : ℕ) : ℕ := 2 ^ 15 * ν - 1

theorem Kp_succ {ν : ℕ} (hν : 1 ≤ ν) : Kp ν + 1 = 2 ^ 15 * ν := by
  unfold Kp; have : 1 ≤ 2 ^ 15 * ν := by omega
  omega

theorem N_eq {ν : ℕ} (hν : 1 ≤ ν) : ((ν * (Kp ν + 1) : ℕ) : ℝ) = 2 ^ 15 * (ν : ℝ) ^ 2 := by
  rw [Kp_succ hν]; push_cast; ring

theorem K_le {ν : ℕ} : (Kp ν : ℝ) ≤ 2 ^ 15 * ν := by
  have : Kp ν ≤ 2 ^ 15 * ν := Nat.sub_le _ _
  exact_mod_cast this

theorem poly_P {v ℓ t : ℝ} (hv : 335 ≤ v) (hℓ : ℓ ≤ v / 50 + 3) (_hℓ0 : 0 ≤ ℓ) (ht0 : 0.6931 < t)
    (ht1 : t < 0.6932) :
    2 ^ 15 * v ^ 2 * (15 * t + 2 * ℓ) + 2 ^ 15 * v ^ 2 * (2 ^ 15 * v * (13 * t + ℓ) + 2 ^ 13 * v ^ 2 * t)
      - 2 ^ 15 * v ^ 2 * (2 ^ 15 * v ^ 2 - 1) / 2 * (4 * t) + t
      + 2 ^ 15 * v ^ 2 * (2 ^ 15 * v) * (v * t) ≤ 0 := by
  have hv0 : 0 < v := by linarith
  have h3 : v ^ 3 * 335 ≤ v ^ 4 := by nlinarith [pow_pos hv0 3]
  nlinarith [pow_pos hv0 2, pow_pos hv0 3, pow_pos hv0 4, mul_le_mul_of_nonneg_left hℓ (pow_pos hv0 3).le,
    mul_le_mul_of_nonneg_left hℓ (pow_pos hv0 2).le]

theorem cond_P {ν : ℕ} (hν : 335 ≤ ν) {b₂ : ℕ} (hb : 0 < b₂) (hb₂ : (b₂ : ℝ) < 2 ^ ν) :
    (((ν * (Kp ν + 1)) ! : ℕ) : ℝ) * Xb (Kp ν) (ν * Real.log 2) (2 ^ 9 * ν) 16 ^ (ν * (Kp ν + 1)) /
        16 ^ tri (ν * (Kp ν + 1)) ≤ 1 / (2 * (b₂ : ℝ) ^ sig ν (Kp ν)) := by
  set N := ν * (Kp ν + 1) with hN
  have hν1 : 1 ≤ ν := by omega
  have hv : (335 : ℝ) ≤ ν := by exact_mod_cast hν
  have hv0 : (0 : ℝ) < ν := by linarith
  have hNr : (N : ℝ) = 2 ^ 15 * (ν : ℝ) ^ 2 := N_eq hν1
  have hN0 : (0 : ℝ) < N := by rw [hNr]; positivity
  have ht0 := Real.log_two_gt_d9
  have ht1 := Real.log_two_lt_d9
  have hb0 : (0 : ℝ) < b₂ := by exact_mod_cast hb
  
  have hX : 0 < Xb (Kp ν) (ν * Real.log 2) (2 ^ 9 * ν) 16 := by unfold Xb; positivity
  have hL : 0 < ((N ! : ℕ) : ℝ) * Xb (Kp ν) (ν * Real.log 2) (2 ^ 9 * ν) 16 ^ N / 16 ^ tri N := by
    have := Nat.factorial_pos N; positivity
  have hR : 0 < 1 / (2 * (b₂ : ℝ) ^ sig ν (Kp ν)) := by positivity
  rw [← Real.log_le_log_iff hL hR]
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by have := Nat.factorial_pos N; positivity)
    (by positivity), Real.log_pow, Real.log_pow, Real.log_div one_ne_zero (by positivity), Real.log_one,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hXlog : Real.log (Xb (Kp ν) (ν * Real.log 2) (2 ^ 9 * ν) 16) =
      Kp ν * (13 * Real.log 2 + Real.log ν) + 2 ^ 13 * (ν : ℝ) ^ 2 * Real.log 2 := by
    unfold Xb
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp,
      show (16 : ℝ) * (2 ^ 9 * ν) = 2 ^ 13 * ν by ring, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    push_cast; ring
  rw [hXlog]
  have hfact := log_factorial_le N
  have hlogN : Real.log N = 15 * Real.log 2 + 2 * Real.log ν := by
    rw [hNr, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
  have hlogb : Real.log b₂ ≤ ν * Real.log 2 := by
    have := Real.log_lt_log hb0 hb₂
    rw [Real.log_pow] at this; linarith
  have hlogb0 : 0 ≤ Real.log b₂ := Real.log_nonneg (by exact_mod_cast hb)
  have hsig := sig_le ν (Kp ν)
  have hK := K_le (ν := ν)
  have hK0 : (0 : ℝ) ≤ Kp ν := Nat.cast_nonneg _
  have hℓ := log_le_div50 hv0
  have hℓ0 : 0 ≤ Real.log ν := Real.log_nonneg (by linarith)
  have htri := tri_eq N
  rw [hlog16, htri]
  have hP := poly_P hv hℓ hℓ0 (by linarith : (0.6931 : ℝ) < Real.log 2) (by linarith : Real.log 2 < 0.6932)
  rw [hlogN] at hfact
  rw [hNr] at hfact hsig htri ⊢
  
  have e1 : (sig ν (Kp ν) : ℝ) * Real.log b₂ ≤ 2 ^ 15 * (ν : ℝ) ^ 2 * (2 ^ 15 * ν) * (ν * Real.log 2) := by
    have hs0 : (0 : ℝ) ≤ sig ν (Kp ν) := Nat.cast_nonneg _
    calc (sig ν (Kp ν) : ℝ) * Real.log b₂ ≤ (2 ^ 15 * (ν : ℝ) ^ 2 * Kp ν) * (ν * Real.log 2) :=
          mul_le_mul hsig hlogb hlogb0 (by positivity)
      _ ≤ 2 ^ 15 * (ν : ℝ) ^ 2 * (2 ^ 15 * ν) * (ν * Real.log 2) := by gcongr
  have e2 : 2 ^ 15 * (ν : ℝ) ^ 2 * (Kp ν * (13 * Real.log 2 + Real.log ν) + 2 ^ 13 * (ν : ℝ) ^ 2 * Real.log 2) ≤
      2 ^ 15 * (ν : ℝ) ^ 2 * (2 ^ 15 * ν * (13 * Real.log 2 + Real.log ν) + 2 ^ 13 * (ν : ℝ) ^ 2 * Real.log 2) := by
    have : (0 : ℝ) ≤ 13 * Real.log 2 + Real.log ν := by linarith
    gcongr
  nlinarith

theorem poly_final {v ℓ t : ℝ} (hv : 335 ≤ v) (hℓ : ℓ ≤ v / 50 + 3) (_hℓ0 : 0 ≤ ℓ) (ht0 : 0.6931 < t)
    (ht1 : t < 0.6932) (u : ℝ) (_hu0 : 0 ≤ u) (hu : u ≤ 2) :
    (15 * t + 2 * ℓ) + 2 ^ 15 * v ^ 2 * (15 * t + 2 * ℓ)
      + 2 ^ 15 * v ^ 2 * (u + (2 ^ 15 * v * (9 * t + ℓ) + v * t * (2 ^ 9 * v))) + (7 * t + 2 * ℓ)
      + 2 ^ 15 * v ^ 2 * (2 ^ 15 * v ^ 2 * (15 * t + 2 * ℓ)) + (2 ^ 15 * v ^ 2) ^ 2 * u
      + (2 ^ 15 * v ^ 2) ^ 2 * (v * t) ≤ 10 ^ 12 * v ^ 5 := by
  have hv0 : 0 < v := by linarith
  nlinarith [pow_pos hv0 2, pow_pos hv0 3, pow_pos hv0 4, pow_pos hv0 5,
    mul_le_mul_of_nonneg_left hℓ (pow_pos hv0 4).le, mul_le_mul_of_nonneg_left hℓ (pow_pos hv0 2).le,
    mul_le_mul_of_nonneg_left hℓ (pow_pos hv0 3).le]

theorem log_three_le : Real.log 3 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have := Real.exp_one_gt_d9
  calc (3 : ℝ) ≤ 2.7182818283 ^ 2 := by norm_num
    _ ≤ Real.exp 1 ^ 2 := by gcongr
    _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num

theorem final_ge {ν : ℕ} (hν : 335 ≤ ν) {b₂ : ℕ} (hb : 0 < b₂) (hb₂ : (b₂ : ℝ) < 2 ^ ν) {T : ℝ}
    (hT : (∏ k : Fin (ν * (Kp ν + 1)), (1 / ((k : ℕ)! : ℝ))) * (Real.log 2 / 2) ^ tri (ν * (Kp ν + 1)) *
      (1 / (b₂ : ℝ)) ^ ((ν * (Kp ν + 1)) ^ 2) ≤ T) :
    Real.exp (-(10 ^ 12 * (ν : ℝ) ^ 5)) ≤
      (b₂ : ℝ) * T / (((ν * (Kp ν + 1) : ℕ) : ℝ) * (((ν * (Kp ν + 1)) ! : ℕ) : ℝ) *
        (3 * Xb (Kp ν) (ν * Real.log 2) (2 ^ 9 * ν) 1) ^ (ν * (Kp ν + 1)) * ((ν : ℝ) * (2 ^ 7 * ν : ℕ))) := by
  set N := ν * (Kp ν + 1) with hN
  have hν1 : 1 ≤ ν := by omega
  have hv : (335 : ℝ) ≤ ν := by exact_mod_cast hν
  have hv0 : (0 : ℝ) < ν := by linarith
  have hNr : (N : ℝ) = 2 ^ 15 * (ν : ℝ) ^ 2 := N_eq hν1
  have hN0 : (0 : ℝ) < N := by rw [hNr]; positivity
  have ht0 := Real.log_two_gt_d9
  have ht1 := Real.log_two_lt_d9
  have hlog2 : 0 < Real.log 2 := by linarith
  have hb0 : (0 : ℝ) < b₂ := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b₂ := by exact_mod_cast hb
  set X1 := Xb (Kp ν) (ν * Real.log 2) (2 ^ 9 * ν) 1 with hX1
  have hX1p : 0 < X1 := by unfold Xb at hX1; rw [hX1]; positivity
  set c := Real.log 2 / 2 with hc
  have hc0 : 0 < c := by positivity
  set T0 := (∏ k : Fin N, (1 / ((k : ℕ)! : ℝ))) * c ^ tri N * (1 / (b₂ : ℝ)) ^ (N ^ 2) with hT0
  have hT0p : 0 < T0 := by
    have : 0 < ∏ k : Fin N, (1 / ((k : ℕ)! : ℝ)) := Finset.prod_pos fun k _ => by positivity
    positivity
  set den := (N : ℝ) * ((N ! : ℕ) : ℝ) * (3 * X1) ^ N * ((ν : ℝ) * (2 ^ 7 * ν : ℕ)) with hden
  have hdenp : 0 < den := by have := Nat.factorial_pos N; positivity
  
  have hℓ := log_le_div50 hv0
  have hℓ0 : 0 ≤ Real.log ν := Real.log_nonneg (by linarith)
  have hlogN : Real.log N = 15 * Real.log 2 + 2 * Real.log ν := by
    rw [hNr, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have hfactN := log_factorial_le N
  have hlogT0 : -((N : ℝ) * ((N : ℝ) * Real.log N)) - (N : ℝ) ^ 2 * Real.log 3 - (N : ℝ) ^ 2 * (ν * Real.log 2) ≤
      Real.log T0 := by
    rw [hT0, Real.log_mul (by positivity) (by positivity), Real.log_mul (by
      exact (Finset.prod_pos fun k _ => by positivity).ne') (by positivity),
      Real.log_prod (fun k _ => by positivity), Real.log_pow, Real.log_pow, one_div, Real.log_inv]
    have h1 : -((N : ℝ) * ((N : ℝ) * Real.log N)) ≤ ∑ k : Fin N, Real.log (1 / ((k : ℕ)! : ℝ)) := by
      have : ∀ k : Fin N, -((N : ℝ) * Real.log N) ≤ Real.log (1 / ((k : ℕ)! : ℝ)) := by
        intro k
        rw [one_div, Real.log_inv, neg_le_neg_iff]
        have hk : ((k : ℕ)! : ℝ) ≤ (N ! : ℝ) := by exact_mod_cast Nat.factorial_le k.2.le
        exact (Real.log_le_log (by positivity) hk).trans hfactN
      calc -((N : ℝ) * ((N : ℝ) * Real.log N)) = ∑ _k : Fin N, -((N : ℝ) * Real.log N) := by simp
        _ ≤ _ := Finset.sum_le_sum fun k _ => this k
    have h2 : -((N : ℝ) ^ 2 * Real.log 3) ≤ (tri N : ℝ) * Real.log c := by
      have hc3 : (1 : ℝ) / 3 ≤ c := by rw [hc]; linarith
      have hlc : -Real.log 3 ≤ Real.log c := by
        have := Real.log_le_log (by norm_num) hc3
        rwa [one_div, Real.log_inv] at this
      have hlc0 : Real.log c ≤ 0 := Real.log_nonpos hc0.le (by rw [hc]; linarith)
      have htri := tri_le N
      have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have ht0' : (0 : ℝ) ≤ tri N := Nat.cast_nonneg _
      nlinarith
    have h3 : -((N : ℝ) ^ 2 * (ν * Real.log 2)) ≤ ((N ^ 2 : ℕ) : ℝ) * -Real.log b₂ := by
      have := Real.log_lt_log hb0 hb₂
      rw [Real.log_pow] at this
      push_cast
      have : 0 ≤ (N : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  have hlogden : Real.log den ≤ Real.log N + (N : ℝ) * Real.log N + (N : ℝ) * (Real.log 3 +
      (2 ^ 15 * ν * (9 * Real.log 2 + Real.log ν) + ν * Real.log 2 * (2 ^ 9 * ν))) + (7 * Real.log 2 + 2 * Real.log ν) := by
    rw [hden, Real.log_mul (by positivity) (by positivity), Real.log_mul (by have := Nat.factorial_pos N; positivity)
      (by positivity), Real.log_mul (by positivity) (by have := Nat.factorial_pos N; positivity), Real.log_pow,
      Real.log_mul (by norm_num) hX1p.ne']
    have hXl : Real.log X1 ≤ 2 ^ 15 * ν * (9 * Real.log 2 + Real.log ν) + ν * Real.log 2 * (2 ^ 9 * ν) := by
      rw [hX1, Xb, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp,
        show (1 : ℝ) * (2 ^ 9 * ν) = 2 ^ 9 * ν by ring, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hK := K_le (ν := ν)
      have : (0 : ℝ) ≤ 9 * Real.log 2 + Real.log ν := by linarith
      push_cast
      have h' : (Kp ν : ℝ) * (9 * Real.log 2 + Real.log ν) ≤ 2 ^ 15 * ν * (9 * Real.log 2 + Real.log ν) := by gcongr
      linarith
    have hLS : Real.log ((ν : ℝ) * (2 ^ 7 * ν : ℕ)) = 7 * Real.log 2 + 2 * Real.log ν := by
      push_cast
      rw [show (ν : ℝ) * (128 * ν) = 2 ^ 7 * (ν : ℝ) ^ 2 by ring, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]; push_cast; ring
    rw [hLS]
    have hNX := mul_le_mul_of_nonneg_left hXl hN0.le
    linarith
  have hpoly := poly_final hv hℓ hℓ0 (by linarith : (0.6931 : ℝ) < Real.log 2)
    (by linarith : Real.log 2 < 0.6932) (Real.log 3) (Real.log_nonneg (by norm_num)) log_three_le
  have hkey : Real.log den - Real.log T0 ≤ 10 ^ 12 * (ν : ℝ) ^ 5 := by
    rw [hlogN] at hlogT0 hlogden
    rw [hNr] at hlogT0 hlogden
    linarith
  
  have hq : Real.exp (-(10 ^ 12 * (ν : ℝ) ^ 5)) ≤ T0 / den := by
    rw [← Real.exp_log (by positivity : 0 < T0 / den), Real.log_div hT0p.ne' hdenp.ne']
    exact Real.exp_le_exp.mpr (by linarith)
  calc Real.exp (-(10 ^ 12 * (ν : ℝ) ^ 5)) ≤ T0 / den := hq
    _ ≤ T / den := by gcongr
    _ ≤ (b₂ : ℝ) * T / den := by
        have hT : 0 ≤ T := le_trans hT0p.le hT
        rw [mul_div_assoc]
        exact le_mul_of_one_le_left (by positivity) hb1

end

end Logs23
end

section
-- Logs23.TwoLog
namespace Logs23

open Finset Real Steiner

open scoped Nat

noncomputable section

theorem NRS {ν : ℕ} (hν : 1 ≤ ν) : ν * (Kp ν + 1) = 2 ^ 8 * ν * (2 ^ 7 * ν) := by
  rw [Kp_succ hν]; ring

def cE {ν : ℕ} (hν : 1 ≤ ν) : Fin (ν * (Kp ν + 1)) ≃ Fin (2 ^ 8 * ν) × Fin (2 ^ 7 * ν) :=
  (finCongr (NRS hν)).trans finProdFinEquiv.symm

def rrG {ν : ℕ} (hν : 1 ≤ ν) (j : Fin (ν * (Kp ν + 1))) : ℕ := ((cE hν j).1 : ℕ) + 1
def ssG {ν : ℕ} (hν : 1 ≤ ν) (j : Fin (ν * (Kp ν + 1))) : ℕ := ((cE hν j).2 : ℕ)

theorem grid_injective {ν : ℕ} (hν : 1 ≤ ν) {b₁ b₂ : ℕ} (hcop : Nat.Coprime b₁ b₂) (hS : 2 ^ 7 * ν ≤ b₂) :
    Function.Injective fun j => rrG hν j * b₂ + ssG hν j * b₁ := by
  intro i j hij
  simp only at hij
  have hz : ((rrG hν i : ℤ) - rrG hν j) * b₂ = ((ssG hν j : ℤ) - ssG hν i) * b₁ := by
    have : ((rrG hν i * b₂ + ssG hν i * b₁ : ℕ) : ℤ) = ((rrG hν j * b₂ + ssG hν j * b₁ : ℕ) : ℤ) := by
      rw [hij]
    push_cast at this; linarith
  have hcop' : IsCoprime (b₂ : ℤ) b₁ := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have hdvd : (b₂ : ℤ) ∣ ((ssG hν j : ℤ) - ssG hν i) := hcop'.dvd_of_dvd_mul_right ⟨(rrG hν i : ℤ) - rrG hν j, by rw [← hz]; ring⟩
  have hsj : ssG hν j < 2 ^ 7 * ν := (cE hν j).2.2
  have hsi : ssG hν i < 2 ^ 7 * ν := (cE hν i).2.2
  have hs : ssG hν j = ssG hν i := by
    have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
    omega
  have hr : rrG hν i = rrG hν j := by
    rw [hs, sub_self, zero_mul] at hz
    have hb : (b₂ : ℤ) ≠ 0 := by
      have : 0 < b₂ := lt_of_lt_of_le (by positivity) hS
      exact_mod_cast this.ne'
    have := mul_eq_zero.mp hz
    rcases this with h | h
    · omega
    · exact absurd h hb
  apply (cE hν).injective
  simp only [rrG, ssG] at hs hr
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext hs.symm)

theorem abs_vprod_ge {N : ℕ} (ζ : Fin N → ℝ) {b : ℝ} (hb : 1 ≤ b) (hsep : ∀ i j, i ≠ j → 1 / b ≤ |ζ j - ζ i|) :
    (1 / b) ^ (N ^ 2) ≤ |vprod ζ| := by
  have hb0 : 0 < 1 / b := by positivity
  have hb1 : 1 / b ≤ 1 := by rw [div_le_one (by linarith)]; exact hb
  rw [vprod, Finset.abs_prod]
  calc (1 / b) ^ (N ^ 2) = ∏ _i : Fin N, (1 / b) ^ N := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, sq]
    _ ≤ ∏ i : Fin N, |∏ j ∈ Ioi i, (ζ j - ζ i)| := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        rw [Finset.abs_prod]
        calc (1 / b) ^ N ≤ (1 / b) ^ (Ioi i).card := by
              apply pow_le_pow_of_le_one hb0.le hb1
              calc (Ioi i).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
                _ = N := by simp
          _ = ∏ _j ∈ Ioi i, 1 / b := (Finset.prod_const _).symm
          _ ≤ ∏ j ∈ Ioi i, |ζ j - ζ i| :=
              Finset.prod_le_prod₀ (fun j _ => hb0.le) fun j hj => hsep i j (ne_of_lt (Finset.mem_Ioi.mp hj))

theorem b1_lt {b₁ b₂ : ℕ} (hb : 4 ≤ b₂) (hΛ : |(b₁ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3| < 1) :
    b₁ < 2 * b₂ := by
  by_contra h
  rw [not_lt] at h
  have h' : (2 * b₂ : ℝ) ≤ b₁ := by exact_mod_cast h
  have hl : Real.log 3 ≤ 2 * Real.log 2 - 1 / 4 := by
    have h43 : (1 : ℝ) - 1 / (4 / 3) ≤ Real.log (4 / 3) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      simpa [one_div] using this
    have : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb' : (4 : ℝ) ≤ b₂ := by exact_mod_cast hb
  have : 1 ≤ (b₁ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3 := by nlinarith
  have := le_abs_self ((b₁ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3)
  linarith

theorem two_pow_ge_sq {n : ℕ} (hn : 20 ≤ n) : 2 ^ 7 * n ^ 2 ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
    have h2 : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
      rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]; ring
    rw [h2]
    calc 2 ^ 7 * (n + 1) ^ 2 ≤ 2 ^ 7 * (2 * n ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 2 * (2 ^ 7 * n ^ 2) := by ring
      _ ≤ 2 * 2 ^ (n - 1) := Nat.mul_le_mul_left _ ih

theorem coprime_case {b₁ b₂ : ℕ} (hb₂ : 2 ^ 334 ≤ b₂) (hcop : Nat.Coprime b₁ b₂) :
    Real.exp (-(10 ^ 12 * ((Nat.log 2 b₂ + 1 : ℕ) : ℝ) ^ 5)) ≤
      |(b₁ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3| := by
  set Λ := (b₁ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3 with hΛ
  set ν := Nat.log 2 b₂ + 1 with hνdef
  by_cases hbig : 1 ≤ |Λ|
  · refine le_trans (le_of_lt ?_) hbig
    have : (0 : ℝ) < ((ν : ℕ) : ℝ) := by positivity
    have := pow_pos this 5
    calc Real.exp (-(10 ^ 12 * ((ν : ℕ) : ℝ) ^ 5)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  rw [not_le] at hbig
  have hb0 : 0 < b₂ := lt_of_lt_of_le (by positivity) hb₂
  have hν : 335 ≤ ν := by
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hb₂; omega
  have hν1 : 1 ≤ ν := by omega
  have hlt : (b₂ : ℝ) < 2 ^ ν := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b₂
    exact_mod_cast this
  have hge : 2 ^ (ν - 1) ≤ b₂ := by
    have := Nat.pow_log_le_self 2 hb0.ne'
    rwa [show ν - 1 = Nat.log 2 b₂ by omega]
  have hpow : 2 ^ 7 * ν ^ 2 ≤ b₂ := (two_pow_ge_sq (by omega)).trans hge
  have hS : 2 ^ 7 * ν ≤ b₂ := le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero ν)) hpow
  have hb4 : 4 ≤ b₂ := le_trans (by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 ≤ 334 by norm_num)) hb₂
  have hb1 : b₁ < 2 * b₂ := b1_lt hb4 hbig
  have hbr : (0 : ℝ) < b₂ := by exact_mod_cast hb0
  have hθ : (b₁ : ℝ) / b₂ < 2 := by
    rw [div_lt_iff₀ hbr]; exact_mod_cast hb1
  have hθ0 : (0 : ℝ) ≤ (b₁ : ℝ) / b₂ := by positivity
  
  have hmain := prop_main (L := ν) (K := Kp ν) (rrG hν1) (ssG hν1) b₁ b₂ (2 ^ 7 * ν) hb0
    (fun j => by simp [rrG]) (fun j => (cE hν1 j).2.2) (grid_injective hν1 hcop hS)
    (zmax := 2 ^ 9 * ν) (lmax := ν * Real.log 2)
    (fun j => by
      have hr : ((rrG hν1 j : ℕ) : ℝ) ≤ 2 ^ 8 * ν := by
        have : rrG hν1 j ≤ 2 ^ 8 * ν := (cE hν1 j).1.2
        exact_mod_cast this
      have hs : ((ssG hν1 j : ℕ) : ℝ) ≤ 2 ^ 7 * ν := by
        have : ssG hν1 j ≤ 2 ^ 7 * ν := (cE hν1 j).2.2.le
        exact_mod_cast this
      have hs0 : (0 : ℝ) ≤ ssG hν1 j := Nat.cast_nonneg _
      have hm := mul_le_mul hs hθ.le hθ0 (by positivity)
      have : (2 : ℝ) ^ 9 * ν = 2 ^ 8 * ν + 2 ^ 7 * ν * 2 := by ring
      linarith)
    (fun l => by
      have : ((l : ℕ) : ℝ) + 1 ≤ ν := by exact_mod_cast l.2
      simp only [lam]
      exact mul_le_mul_of_nonneg_right this (Real.log_pos (by norm_num)).le)
    (by
      rw [abs_div, abs_of_pos hbr]
      have h7 : ((ν : ℝ) * ((2 ^ 7 * ν : ℕ) : ℝ)) ≤ b₂ := by
        have : ν * (2 ^ 7 * ν) ≤ b₂ := by
          calc ν * (2 ^ 7 * ν) = 2 ^ 7 * ν ^ 2 := by ring
            _ ≤ b₂ := hpow
        exact_mod_cast this
      rw [← mul_div_assoc, div_le_one hbr]
      have h0 : (0 : ℝ) ≤ (ν : ℝ) * ((2 ^ 7 * ν : ℕ) : ℝ) := by positivity
      calc (ν : ℝ) * ((2 ^ 7 * ν : ℕ) : ℝ) * |Λ| ≤ (ν : ℝ) * ((2 ^ 7 * ν : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hbig.le h0
        _ ≤ b₂ := by linarith)
    (by norm_num : (1 : ℝ) ≤ 16) (cond_P hν hb0 hlt)
  
  have hsep : ∀ i j : Fin (ν * (Kp ν + 1)), i ≠ j →
      1 / (b₂ : ℝ) ≤ |((rrG hν1 j : ℝ) + ssG hν1 j * ((b₁ : ℝ) / b₂)) -
        ((rrG hν1 i : ℝ) + ssG hν1 i * ((b₁ : ℝ) / b₂))| := by
    intro i j hij
    have hne : ((rrG hν1 j * b₂ + ssG hν1 j * b₁ : ℕ) : ℤ) - ((rrG hν1 i * b₂ + ssG hν1 i * b₁ : ℕ) : ℤ) ≠ 0 := by
      intro h
      apply hij
      apply grid_injective hν1 hcop hS
      simp only
      exact_mod_cast (sub_eq_zero.mp h).symm
    have h1 := Int.one_le_abs hne
    have h1r : (1 : ℝ) ≤ |(((rrG hν1 j * b₂ + ssG hν1 j * b₁ : ℕ) : ℤ) -
        ((rrG hν1 i * b₂ + ssG hν1 i * b₁ : ℕ) : ℤ) : ℝ)| := by exact_mod_cast h1
    have heq : ((rrG hν1 j : ℝ) + ssG hν1 j * ((b₁ : ℝ) / b₂)) - ((rrG hν1 i : ℝ) + ssG hν1 i * ((b₁ : ℝ) / b₂)) =
        (((rrG hν1 j * b₂ + ssG hν1 j * b₁ : ℕ) : ℤ) - ((rrG hν1 i * b₂ + ssG hν1 i * b₁ : ℕ) : ℤ) : ℝ) / b₂ := by
      push_cast; field_simp
    rw [heq, abs_div, abs_of_pos hbr]
    exact div_le_div_of_nonneg_right h1r hbr.le
  have hV := abs_vprod_ge (fun j => (rrG hν1 j : ℝ) + ssG hν1 j * ((b₁ : ℝ) / b₂))
    (by exact_mod_cast hb0 : (1 : ℝ) ≤ b₂) hsep
  have hfin := final_ge hν hb0 hlt (T := Tlow (ν * (Kp ν + 1))
    (fun j => (rrG hν1 j : ℝ) + ssG hν1 j * ((b₁ : ℝ) / b₂))) (by
      rw [Tlow]
      have : 0 ≤ (∏ k : Fin (ν * (Kp ν + 1)), (1 / ((k : ℕ)! : ℝ))) * (Real.log 2 / 2) ^ tri (ν * (Kp ν + 1)) := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        exact mul_nonneg (Finset.prod_nonneg fun k _ => by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hV this)
  exact hfin.trans hmain

theorem two_log_lower_thm : two_log_lower := by
  intro b₁ b₂ hb₂
  have hb0 : 0 < b₂ := lt_of_lt_of_le (by positivity) hb₂
  have hg0 : 0 < Nat.gcd b₁ b₂ := Nat.gcd_pos_of_pos_right _ hb0
  obtain ⟨c₁, hc₁⟩ := Nat.gcd_dvd_left b₁ b₂
  obtain ⟨c₂, hc₂⟩ := Nat.gcd_dvd_right b₁ b₂
  have hcop : Nat.Coprime c₁ c₂ := by
    have := Nat.coprime_div_gcd_div_gcd (m := b₁) (n := b₂) hg0
    rwa [Nat.div_eq_of_eq_mul_right hg0 hc₁, Nat.div_eq_of_eq_mul_right hg0 hc₂] at this
  generalize Nat.gcd b₁ b₂ = g at hc₁ hc₂ hg0
  have hc₂0 : 0 < c₂ := by
    rcases Nat.eq_zero_or_pos c₂ with h | h
    · rw [h, mul_zero] at hc₂; omega
    · exact h
  
  have hΛ : (b₁ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3 = g * ((c₁ : ℝ) * Real.log 2 - (c₂ : ℝ) * Real.log 3) := by
    rw [hc₁, hc₂]; push_cast; ring
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have hge : |(c₁ : ℝ) * Real.log 2 - (c₂ : ℝ) * Real.log 3| ≤ |(b₁ : ℝ) * Real.log 2 - (b₂ : ℝ) * Real.log 3| := by
    rw [hΛ, abs_mul, abs_of_pos (show (0 : ℝ) < g by linarith)]
    exact le_mul_of_one_le_left (abs_nonneg _) hgr
  refine le_trans ?_ hge
  have hν0 : (0 : ℝ) < ((Nat.log 2 b₂ + 1 : ℕ) : ℝ) := by positivity
  by_cases hsmall : c₂ < qBr'
  · 
    have h1 := bridge_gap_thm c₂ (c₁ : ℤ) hc₂0 hsmall
    have h2 := bridge_value_thm
    push_cast at h1
    refine le_trans ?_ (h2.trans h1)
    
    have h101 : (101 : ℝ) * Real.log 10 ≤ 10 ^ 12 * ((Nat.log 2 b₂ + 1 : ℕ) : ℝ) ^ 5 := by
      have hl10 : Real.log 10 ≤ 10 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10); linarith
      have : (1 : ℝ) ≤ ((Nat.log 2 b₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      have := one_le_pow₀ this (n := 5)
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10)]
    calc Real.exp (-(10 ^ 12 * ((Nat.log 2 b₂ + 1 : ℕ) : ℝ) ^ 5)) ≤ Real.exp (-(101 * Real.log 10)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 10 ^ 101 := by
          rw [show -(101 * Real.log 10) = -Real.log (10 ^ 101) by rw [Real.log_pow]; push_cast; ring,
            Real.exp_neg, Real.exp_log (by positivity), one_div]
  · 
    rw [not_lt] at hsmall
    have hq : 2 ^ 334 ≤ qBr' := by unfold qBr'; decide +kernel
    have hc : 2 ^ 334 ≤ c₂ := hq.trans hsmall
    refine le_trans ?_ (coprime_case hc hcop)
    apply Real.exp_le_exp.mpr
    have hmono : Nat.log 2 c₂ ≤ Nat.log 2 b₂ := Nat.log_mono_right (by rw [hc₂]; exact Nat.le_mul_of_pos_left _ hg0)
    have : ((Nat.log 2 c₂ + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 b₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hmono
    have : ((Nat.log 2 c₂ + 1 : ℕ) : ℝ) ^ 5 ≤ ((Nat.log 2 b₂ + 1 : ℕ) : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) this 5
    linarith

theorem pow5_le_two_pow {n : ℕ} (hn : 335 ≤ n) : 10 ^ 12 * n ^ 5 ≤ 2 ^ (n - 3) := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have h1 : (n + 1) ^ 5 ≤ 2 * n ^ 5 := by
      have hn' : (335 : ℝ) ≤ n := by exact_mod_cast hn
      have h0 : (0 : ℝ) ≤ n := by linarith
      have a5 : 335 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := by
        have := mul_le_mul_of_nonneg_right hn' (pow_nonneg h0 4); nlinarith [this]
      have a4 : 335 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
        have := mul_le_mul_of_nonneg_right hn' (pow_nonneg h0 3); nlinarith [this]
      have a3 : 335 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_right hn' (pow_nonneg h0 2); nlinarith [this]
      have a2 : 335 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have e : ((n : ℝ) + 1) ^ 5 = (n : ℝ) ^ 5 + 5 * n ^ 4 + 10 * n ^ 3 + 10 * n ^ 2 + 5 * n + 1 := by ring
      have hr : ((n : ℝ) + 1) ^ 5 ≤ 2 * (n : ℝ) ^ 5 := by rw [e]; linarith
      exact_mod_cast hr
    have h2 : 2 ^ (n + 1 - 3) = 2 * 2 ^ (n - 3) := by
      rw [show n + 1 - 3 = (n - 3) + 1 by omega, pow_succ]; ring
    rw [h2]
    calc 10 ^ 12 * (n + 1) ^ 5 ≤ 10 ^ 12 * (2 * n ^ 5) := Nat.mul_le_mul_left _ h1
      _ = 2 * (10 ^ 12 * n ^ 5) := by ring
      _ ≤ 2 * 2 ^ (n - 3) := Nat.mul_le_mul_left _ ih

theorem lam_lower_large_thm : lam_lower_large := by
  intro k l hk
  have h := two_log_lower_thm (k + l) k hk
  set ν := Nat.log 2 k + 1 with hν
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hν335 : 335 ≤ ν := by have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hk; omega
  have hge : 2 ^ (ν - 1) ≤ k := by
    have := Nat.pow_log_le_self 2 hk0.ne'
    rwa [show ν - 1 = Nat.log 2 k by omega]
  have hLam : |((k + l : ℕ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| = |Lam k l| := by rfl
  rw [hLam] at h
  refine le_trans ?_ h
  
  have hpow := pow5_le_two_pow hν335
  have hpowr : (10 : ℝ) ^ 12 * (ν : ℝ) ^ 5 ≤ 2 ^ (ν - 3) := by exact_mod_cast hpow
  have hkr : (2 : ℝ) ^ (ν - 1) ≤ k := by exact_mod_cast hge
  have h2k : (2 : ℝ) ^ (k - 1) ≤ 2 ^ k - 1 := by
    have : (1 : ℝ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
    have h' : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    linarith
  have hexp : Real.exp (10 ^ 12 * (ν : ℝ) ^ 5) ≤ 2 ^ (k - 1) := by
    
    have hlog2 := Real.log_two_gt_d9
    have h3 : (2 : ℝ) ^ (ν - 3) ≤ ((k - 1 : ℕ) : ℝ) * Real.log 2 := by
      have h4 : (2 : ℝ) ^ (ν - 1) = 4 * 2 ^ (ν - 3) := by
        rw [show ν - 1 = (ν - 3) + 2 by omega, pow_add]; ring
      have h5 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have h6 : (1 : ℝ) ≤ 2 ^ (ν - 3) := one_le_pow₀ (by norm_num)
      rw [h5]
      set X := (2 : ℝ) ^ (ν - 3) with hX
      have hk4 : 4 * X - 1 ≤ (k : ℝ) - 1 := by linarith
      have hl0 : (0 : ℝ) ≤ Real.log 2 := by linarith
      have hm := mul_le_mul_of_nonneg_right hk4 hl0
      have hm2 : (4 * X - 1) * 0.6931 ≤ (4 * X - 1) * Real.log 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    calc Real.exp (10 ^ 12 * (ν : ℝ) ^ 5) ≤ Real.exp (((k - 1 : ℕ) : ℝ) * Real.log 2) :=
          Real.exp_le_exp.mpr (hpowr.trans h3)
      _ = 2 ^ (k - 1) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]; norm_cast
  have hpos : (0 : ℝ) < 2 ^ k - 1 := by
    have : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) (hexp.trans h2k)

theorem lam_lower_thm : lam_lower := by
  intro k l hk
  by_cases hsmall : k < qBr'
  · exact lam_lower_bridge_thm k l hk hsmall
  · have hq : 2 ^ 334 ≤ qBr' := by unfold qBr'; decide +kernel
    exact lam_lower_large_thm k l (hq.trans (le_of_not_gt hsmall))

theorem steiner_nh_thm : steiner_nh := (reduction_thm lam_lower_thm).1
theorem steiner_int_nh_thm : steiner_int_nh := (reduction_thm lam_lower_thm).2.1
theorem steiner_cycle_nh_thm : steiner_cycle_nh := (reduction_thm lam_lower_thm).2.2.1
theorem steiner_cycle_int_nh_thm : steiner_cycle_int_nh := (reduction_thm lam_lower_thm).2.2.2.1
theorem tstar_circuit_nh_thm : tstar_circuit_nh := (reduction_thm lam_lower_thm).2.2.2.2

end

end Logs23
end

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Steiner's (1977) theorem that there is no non-trivial positive
    Collatz 1-cycle (circuit of `k` odd steps `(3n+1)/2` followed by `l` halving steps returning to `n`,
    equivalently `(2^(k+l) - 3^k) * n = (3^k - 2^k) * 1` with `k ≥ 1, l ≥ 1` and `n > 1`).
    Parameter `C = 0` certifies zero non-trivial 1-cycles. -/
def B22CollatzSteinerNo1CycleBound (C : ℝ) : Prop :=
  0 ≤ C ∧
  (C = 0 → ∀ k l n : ℕ, 1 ≤ k → 1 ≤ l → 1 < n →
    (2 ^ (k + l) : ℤ) * (n : ℤ) - (3 ^ k : ℤ) * (n : ℤ) ≠ (3 ^ k : ℤ) - (2 ^ k : ℤ))

end SharpBounds

namespace SharpBounds
theorem target_bound : B22CollatzSteinerNo1CycleBound 0 := by
  refine ⟨le_rfl,?_⟩
  intro _ k l n hk hl hn he
  rw [pow_add] at he
  have HZ : (3:ℤ)^k*((n:ℤ)+1) = 2^k*(2^l*(n:ℤ)+1) := by linarith only [he]
  have H : (3:ℕ)^k*(n+1) = 2^k*(2^l*n+1) := by exact_mod_cast HZ
  have hc : Nat.Coprime (2^k) (3^k) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  obtain ⟨v,hv⟩ := hc.dvd_of_dvd_mul_left (show (2:ℕ)^k ∣ 3^k*(n+1) from ⟨_,H⟩)
  have hvpos : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr (fun hz => by simpa [hz] using hv)
  have hev : (n:ℤ)+1 = 2^k*(v:ℤ) := by exact_mod_cast hv
  rw [hev] at HZ
  have hs : 3^k*(v:ℤ) - (2^l*(n:ℤ)+1) = 0 := by
    apply (mul_eq_zero.mp (_ : (2:ℤ)^k * _ = 0)).resolve_left (pow_ne_zero _ (by norm_num))
    linarith only [HZ]
  have hdav : Steiner.DavisonEq k l v := by
    unfold Steiner.DavisonEq
    rw [pow_add]
    linear_combination (2:ℤ)^l * (-hev) - hs
  obtain ⟨rfl,rfl,hv1⟩ := Logs23.steiner_nh_thm k l v hk hl (by exact_mod_cast hvpos) hdav
  norm_num at hv1 hev
  omega
end SharpBounds
#print axioms SharpBounds.target_bound
