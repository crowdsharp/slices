import Pass90RotationPrefix
import Pass90RotationLeft
import Pass90RotationBatch019
import Pass90RotationBatch029
import Pass90RotationBatch039
import Pass90RotationBatch049
import Pass90RotationBatch059
import Pass90RotationBatch069
import Pass90RotationBatch079
import Pass90RotationBatch089
import Pass90RotationBatch099

namespace TwinBrunSieve.Certificate90RotationPure
set_option maxRecDepth 65536
inductive Reached : GridState → Prop where
  | origin : Reached originState
  | move {u v : GridState} : Reached u → validMove u v = true → Reached v

theorem reached_of_path {a b : GridState} {xs : List GridState}
    (ha : Reached a) (hx : checkPath a xs b = true) : Reached b := by
  induction xs generalizing a with
  | nil =>
    have hab : a = b := eq_of_beq hx
    exact hab ▸ ha
  | cons t ts ih =>
    obtain ⟨hm,ht⟩ := Bool.and_eq_true_iff.mp hx
    exact ih (Reached.move ha hm) ht

theorem full_integer_rotation : Reached ⟨9999,⟨314159251026737,314159269387279⟩,⟨-999999950661151821,-999999950642796477⟩,-32894896616,-32894886397⟩ := by
  have h0 := Reached.origin
  have h1 := reached_of_path h0 checkedRotation0
  have h2 := reached_of_path h1 checkedRotation1
  have h3 := reached_of_path h2 checkedRotation2
  have h4 := reached_of_path h3 checkedRotation3
  have h5 := reached_of_path h4 checkedRotation4
  have h6 := reached_of_path h5 checkedRotation5
  have h7 := reached_of_path h6 checkedRotation6
  have h8 := reached_of_path h7 checkedRotation7
  have h9 := reached_of_path h8 checkedRotation8
  have h10 := reached_of_path h9 checkedRotation9
  have h11 := reached_of_path h10 checkedRotation10
  have h12 := reached_of_path h11 checkedRotation11
  have h13 := reached_of_path h12 checkedRotation12
  have h14 := reached_of_path h13 checkedRotation13
  have h15 := reached_of_path h14 checkedRotation14
  have h16 := reached_of_path h15 checkedRotation15
  have h17 := reached_of_path h16 checkedRotation16
  have h18 := reached_of_path h17 checkedRotation17
  have h19 := reached_of_path h18 checkedRotation18
  have h20 := reached_of_path h19 checkedRotation19
  have h21 := reached_of_path h20 checkedRotation20
  have h22 := reached_of_path h21 checkedRotation21
  have h23 := reached_of_path h22 checkedRotation22
  have h24 := reached_of_path h23 checkedRotation23
  have h25 := reached_of_path h24 checkedRotation24
  have h26 := reached_of_path h25 checkedRotation25
  have h27 := reached_of_path h26 checkedRotation26
  have h28 := reached_of_path h27 checkedRotation27
  have h29 := reached_of_path h28 checkedRotation28
  have h30 := reached_of_path h29 checkedRotation29
  have h31 := reached_of_path h30 checkedRotation30
  have h32 := reached_of_path h31 checkedRotation31
  have h33 := reached_of_path h32 checkedRotation32
  have h34 := reached_of_path h33 checkedRotation33
  have h35 := reached_of_path h34 checkedRotation34
  have h36 := reached_of_path h35 checkedRotation35
  have h37 := reached_of_path h36 checkedRotation36
  have h38 := reached_of_path h37 checkedRotation37
  have h39 := reached_of_path h38 checkedRotation38
  have h40 := reached_of_path h39 checkedRotation39
  have h41 := reached_of_path h40 checkedRotation40
  have h42 := reached_of_path h41 checkedRotation41
  have h43 := reached_of_path h42 checkedRotation42
  have h44 := reached_of_path h43 checkedRotation43
  have h45 := reached_of_path h44 checkedRotation44
  have h46 := reached_of_path h45 checkedRotation45
  have h47 := reached_of_path h46 checkedRotation46
  have h48 := reached_of_path h47 checkedRotation47
  have h49 := reached_of_path h48 checkedRotation48
  have h50 := reached_of_path h49 checkedRotation49
  have h51 := reached_of_path h50 checkedRotation50
  have h52 := reached_of_path h51 checkedRotation51
  have h53 := reached_of_path h52 checkedRotation52
  have h54 := reached_of_path h53 checkedRotation53
  have h55 := reached_of_path h54 checkedRotation54
  have h56 := reached_of_path h55 checkedRotation55
  have h57 := reached_of_path h56 checkedRotation56
  have h58 := reached_of_path h57 checkedRotation57
  have h59 := reached_of_path h58 checkedRotation58
  have h60 := reached_of_path h59 checkedRotation59
  have h61 := reached_of_path h60 checkedRotation60
  have h62 := reached_of_path h61 checkedRotation61
  have h63 := reached_of_path h62 checkedRotation62
  have h64 := reached_of_path h63 checkedRotation63
  have h65 := reached_of_path h64 checkedRotation64
  have h66 := reached_of_path h65 checkedRotation65
  have h67 := reached_of_path h66 checkedRotation66
  have h68 := reached_of_path h67 checkedRotation67
  have h69 := reached_of_path h68 checkedRotation68
  have h70 := reached_of_path h69 checkedRotation69
  have h71 := reached_of_path h70 checkedRotation70
  have h72 := reached_of_path h71 checkedRotation71
  have h73 := reached_of_path h72 checkedRotation72
  have h74 := reached_of_path h73 checkedRotation73
  have h75 := reached_of_path h74 checkedRotation74
  have h76 := reached_of_path h75 checkedRotation75
  have h77 := reached_of_path h76 checkedRotation76
  have h78 := reached_of_path h77 checkedRotation77
  have h79 := reached_of_path h78 checkedRotation78
  have h80 := reached_of_path h79 checkedRotation79
  have h81 := reached_of_path h80 checkedRotation80
  have h82 := reached_of_path h81 checkedRotation81
  have h83 := reached_of_path h82 checkedRotation82
  have h84 := reached_of_path h83 checkedRotation83
  have h85 := reached_of_path h84 checkedRotation84
  have h86 := reached_of_path h85 checkedRotation85
  have h87 := reached_of_path h86 checkedRotation86
  have h88 := reached_of_path h87 checkedRotation87
  have h89 := reached_of_path h88 checkedRotation88
  have h90 := reached_of_path h89 checkedRotation89
  have h91 := reached_of_path h90 checkedRotation90
  have h92 := reached_of_path h91 checkedRotation91
  have h93 := reached_of_path h92 checkedRotation92
  have h94 := reached_of_path h93 checkedRotation93
  have h95 := reached_of_path h94 checkedRotation94
  have h96 := reached_of_path h95 checkedRotation95
  have h97 := reached_of_path h96 checkedRotation96
  have h98 := reached_of_path h97 checkedRotation97
  have h99 := reached_of_path h98 checkedRotation98
  have h100 := reached_of_path h99 checkedRotation99
  exact h100
end TwinBrunSieve.Certificate90RotationPure
