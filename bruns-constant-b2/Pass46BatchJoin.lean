import Pass46RowChecker

namespace TwinBrunSieve.Certificate46

theorem checkRows_append {a b : List Row} (ha : checkRows a = true) (hb : checkRows b = true) :
    checkRows (a++b) = true :=
  List.all_append.trans (congrArg₂ (fun x y : Bool => x && y) ha hb)

end TwinBrunSieve.Certificate46
