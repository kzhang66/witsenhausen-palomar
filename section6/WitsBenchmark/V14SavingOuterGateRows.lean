/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Init

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.GateCount
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option Elab.async false

/-- The number of allowed vertical indices k for i < 480, as a truncated interval length.
    The relation to priceGate is proved separately in V14SavingOuterGateCount. -/
def width (i j : Nat) :=
  let z := i-j + (j-(i+1))
  let lo := (4*j*j-5*(z+1)*(z+1))/2000
  let hi := (9199+(j+1)*(j+1)-z*z)/400
  160 - (160-hi) - lo

def block (f : Nat → Nat) (n : Nat) : Nat := Nat.rec 0 (fun i v => Nat.add v (f i)) n

def scan (j : Nat) := block (fun i => width (i+101) (j+48)) 379

theorem block_add (f : Nat → Nat) (n m : Nat) :
    block f (n+m) = block f n + block (fun k => f (n+k)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change block f (n+m) + f (n+m) =
      block f n + (block (fun k => f (n+k)) m + f (n+m))
    rw [ih,Nat.add_assoc]

private theorem append {n x y : Nat} (h : block scan n = x)
    (step : block (fun j => scan (n+j)) 7 = y) :
    block scan (n+7) = x+y := by
  rw [block_add,h,step]

/- Each group of seven offsets is checked by kernel reduction. -/
private theorem rows00 : block scan 0 = 0 := rfl
private theorem rows01 : block scan 7 = 5352 :=
  append (n := 0) (y := 5352) rows00 (by decide +kernel)
private theorem rows02 : block scan 14 = 12756 :=
  append (n := 7) (y := 7404) rows01 (by decide +kernel)
private theorem rows03 : block scan 21 = 22379 :=
  append (n := 14) (y := 9623) rows02 (by decide +kernel)
private theorem rows04 : block scan 28 = 34375 :=
  append (n := 21) (y := 11996) rows03 (by decide +kernel)
private theorem rows05 : block scan 35 = 48877 :=
  append (n := 28) (y := 14502) rows04 (by decide +kernel)
private theorem rows06 : block scan 42 = 66052 :=
  append (n := 35) (y := 17175) rows05 (by decide +kernel)
private theorem rows07 : block scan 49 = 86080 :=
  append (n := 42) (y := 20028) rows06 (by decide +kernel)
private theorem rows08 : block scan 56 = 109116 :=
  append (n := 49) (y := 23036) rows07 (by decide +kernel)
private theorem rows09 : block scan 63 = 135372 :=
  append (n := 56) (y := 26256) rows08 (by decide +kernel)
private theorem rows10 : block scan 70 = 165040 :=
  append (n := 63) (y := 29668) rows09 (by decide +kernel)
private theorem rows11 : block scan 77 = 198319 :=
  append (n := 70) (y := 33279) rows10 (by decide +kernel)
private theorem rows12 : block scan 84 = 235451 :=
  append (n := 77) (y := 37132) rows11 (by decide +kernel)
private theorem rows13 : block scan 91 = 276729 :=
  append (n := 84) (y := 41278) rows12 (by decide +kernel)
private theorem rows14 : block scan 98 = 322348 :=
  append (n := 91) (y := 45619) rows13 (by decide +kernel)
private theorem rows15 : block scan 105 = 372603 :=
  append (n := 98) (y := 50255) rows14 (by decide +kernel)
private theorem rows16 : block scan 112 = 427753 :=
  append (n := 105) (y := 55150) rows15 (by decide +kernel)
private theorem rows17 : block scan 119 = 488109 :=
  append (n := 112) (y := 60356) rows16 (by decide +kernel)
private theorem rows18 : block scan 126 = 553982 :=
  append (n := 119) (y := 65873) rows17 (by decide +kernel)
private theorem rows19 : block scan 133 = 625684 :=
  append (n := 126) (y := 71702) rows18 (by decide +kernel)
private theorem rows20 : block scan 140 = 703597 :=
  append (n := 133) (y := 77913) rows19 (by decide +kernel)
private theorem rows21 : block scan 147 = 788028 :=
  append (n := 140) (y := 84431) rows20 (by decide +kernel)
private theorem rows22 : block scan 154 = 879272 :=
  append (n := 147) (y := 91244) rows21 (by decide +kernel)
private theorem rows23 : block scan 161 = 977821 :=
  append (n := 154) (y := 98549) rows22 (by decide +kernel)
private theorem rows24 : block scan 168 = 1084039 :=
  append (n := 161) (y := 106218) rows23 (by decide +kernel)
private theorem rows25 : block scan 175 = 1198251 :=
  append (n := 168) (y := 114212) rows24 (by decide +kernel)
private theorem rows26 : block scan 182 = 1320949 :=
  append (n := 175) (y := 122698) rows25 (by decide +kernel)

theorem total : block scan 182 = 1320949 := rows26

end Wits.Gaussian.V14.Geo.OuterTrial.GateCount
