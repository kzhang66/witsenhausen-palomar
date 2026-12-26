/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14ChainEndsBars
public import WitsBenchmark.V14ChainEndsLedger
public import WitsBenchmark.CP85TallyTrialBins_M
public import WitsBenchmark.V14ChainAffineBare
public import WitsBenchmark.PracBlockCore_M

@[expose] public section

/- V14FitBareALane -/
section
namespace Wits.Gaussian.V14.FitPath.Lane
set_option Elab.async false
def top : Nat := 2^63
def modulus : Nat := 1 <<< (64*1203)
def ones : Nat := (modulus-1)/(2^64-1)
def mask : Nat := top*ones
def Small (x : Nat) : Prop := x < modulus ∧ x &&& mask = 0
def test (x y : Nat) : Bool := ((mask-y+x) &&& mask) == mask
def limit (x m : Nat) : Bool :=
  decide (x < modulus ∧ x &&& mask = 0 ∧ test (m*ones) x = true)

end Wits.Gaussian.V14.FitPath.Lane
end

/- V14ChainEndsAudit -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

def scan (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && scan f n

theorem tested {f : Nat → Bool} {m n : Nat} (h : scan f n = true)
    (hm : m < n) : f m = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | ht
    · exact h.1
    exact ih h.2 ht

def rate (k : Nat) :=
  if k < 89 then (3842500*k^2*625-400*k^2*k^2)/(625*625)
  else min 10000000 (400*(520-4*(k-50+1))*(520-4*(k-50+1)))

def tallied (k : Nat) : Bool :=
  let v := bill k
  let w := depot * rate k
  decide (rate k ≤ 100000000) &&
    (Lane.limit v 500000000 &&
    (Lane.limit (v*100000000) 50000000000000000 &&
    (Lane.limit w 50000000000000000 &&
    (Lane.test w (v*100000000) &&
     Lane.test (v*100000000 + 99999999*Lane.ones) w))))

def series (j d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => series j d n + (bill (j+n) >>> (64*(d+n)))

def ledger (k : Nat) : Bool :=
  (cost k == series 1 1 (38+k)) &&
    (tip k == series (89+k) (39+k) (61-k))

theorem depot_size : Lane.limit depot 319152122 = true := by decide +kernel
theorem audit : scan tallied 150 = true := by decide +kernel
theorem entered : scan ledger 51 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainEndsLines -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

def bus (v i : Nat) := (v >>> (64*i)) % 18446744073709551616

def preVol (i l : Nat) := bus volume (i-(39+l))
def postVol (i r : Nat) := bus volume (min 1200 (i+(38+r)))

def leftRow (z : Nat) := if z = 1201 then 700 else if z = 1202 then 763 else z

def leftTest (l z : Nat) : Bool :=
  let i := leftRow z
  let t := leftRaw z l
  let a := preVol i l
  let e := bus (cost l) (1200-i)
  let x := bus (tip l) (1200-i)
  decide (bus aLm z + 29*a ≤ 2000*t ∧
    bus aLx z ≤ t ∧
    bus aRm z + 2000*t ≤ 2000*e + 671*a + 137438953472000 ∧
    bus aRx z + 100*t ≤ 100*(e+x) + 35*a + 6871947673600)

def rightTest (r i : Nat) : Bool :=
  let z := zone i r
  let t := rightRaw i r
  let a := postVol i r
  let e := bus (cost r) i
  let x := bus (tip r) i
  decide (137438953472000 + 671*a + 2000 ≤ bus aLm z + 2000*t + 20*capLeft i ∧
    6871947673600 + 35*a ≤ 100*bus aLx z + 100*t + 100*x + capLeft i ∧
    2000*t + 20*capRight i + (if i < 20 then 0 else 2000) ≤ bus aRm z + 2000*e + 29*a ∧
    100*t + capRight i ≤ bus aRx z + 100*e ∧
    bus face i ≤ bus aLx z + t ∧ e ≤ 4500000000)

def column (k : Nat) : Bool := scan (leftTest k) 1203 && scan (rightTest k) 1201

def approved (j n : Nat) : Bool := scan (fun i => column (j+i)) n

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainEndsEarly -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

def little (r i : Nat) : Bool := decide (postVol i r = 0 ∨
    2000*rightRaw i r + 20*capRight i + 2000 ≤
      bus aRm (zone i r) + 2000*bus (cost r) i + 29*postVol i r)

theorem tiny : scan (fun r => scan (little r) 20) 51 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainEndsLimits -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

theorem grows : scan (fun i => decide (capLeft i ≤ capLeft (i+1))) 1200 = true := by
  decide +kernel

theorem core : scan (fun i => decide (capLeft i + capLeft (min 700 (1000-i)) +
    1680030799200 ≤ 3499781991720)) 701 = true := by decide +kernel

theorem mid : scan (fun i => decide (capLeft i + capLeft (min 730 (1000-i)) +
    1669980832600 ≤ 3499781991720)) 731 = true := by decide +kernel

theorem side : scan (fun i => decide (capLeft i + capLeft (1000-i) ≤ 3499781991720)) 1001 =
    true := by decide +kernel

theorem vertex_cost : scan (fun i => decide (146438953472 ≤ bus face i + bus face (1200-i)))
    1201 = true := by decide +kernel

theorem cap_max : capLeft 730 + 1669893000600 ≤ 3499781991720 ∧
    capLeft 1200 + 1657982686400 ≤ 3499781991720 := by decide +kernel

theorem grows_to {a b : Nat} (hab : a ≤ b) (hb : b ≤ 1200) : capLeft a ≤ capLeft b := by
  induction b with
  | zero => rw [show a = 0 by omega];exact Nat.le_refl _
  | succ n ih =>
    by_cases h : a = n+1
    · rw [h]; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega))
      (of_decide_eq_true (tested grows (show n < 1200 by omega)))

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainEndsRun00 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

theorem run00 : approved 0 1 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainEndsZRun01 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

theorem run01 : approved 1 1 = true := by decide +kernel

theorem run02 : approved 2 1 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainEndsZRun03 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

theorem run03 : approved 3 1 = true := by decide +kernel

theorem run04 : approved 4 1 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainEndsZRun05 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

theorem run05 : approved 5 1 = true := by decide +kernel

theorem run06 : approved 6 1 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainEndsZRun07 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

theorem run07 : approved 7 1 = true := by decide +kernel

theorem run08 : approved 8 1 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Ends
end

/- V14ChainEndsZRun09 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Ends
set_option maxHeartbeats 28000000
set_option maxRecDepth 7200
set_option Elab.async false

theorem run09 : approved 9 1 = true := by decide +kernel

theorem run10 : approved 10 1 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Ends
end
