/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidHighCharge

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 90000000
set_option maxRecDepth 46000
set_option Elab.async false
def MidCell (s : Nat) := Range (Check s 5100) 181 190
theorem mid40 : MidCell 40 := fromFin (by decide +kernel)
theorem mid41 : MidCell 41 := fromFin (by decide +kernel)
theorem mid42 : MidCell 42 := fromFin (by decide +kernel)
theorem mid43 : MidCell 43 := fromFin (by decide +kernel)
theorem mid44 : MidCell 44 := fromFin (by decide +kernel)
theorem mid45 : MidCell 45 := fromFin (by decide +kernel)
theorem mid46 : MidCell 46 := fromFin (by decide +kernel)
theorem mid47 : MidCell 47 := fromFin (by decide +kernel)
theorem mid48 : MidCell 48 := fromFin (by decide +kernel)
theorem mid49 : MidCell 49 := fromFin (by decide +kernel)
theorem mid50 : MidCell 50 := fromFin (by decide +kernel)
theorem mid51 : MidCell 51 := fromFin (by decide +kernel)
theorem mid52 : MidCell 52 := fromFin (by decide +kernel)
theorem mid53 : MidCell 53 := fromFin (by decide +kernel)
theorem mid54 : MidCell 54 := fromFin (by decide +kernel)
theorem mid55 : MidCell 55 := fromFin (by decide +kernel)
theorem mid56 : MidCell 56 := fromFin (by decide +kernel)
theorem mid57 : MidCell 57 := fromFin (by decide +kernel)
theorem mid58 : MidCell 58 := fromFin (by decide +kernel)
theorem mid59 : MidCell 59 := fromFin (by decide +kernel)
theorem mid_zone : Range MidCell 40 60 := by
  intro s hs ht
  by_cases h40 : s=40
  · subst s;exact mid40
  by_cases h41 : s=41
  · subst s;exact mid41
  by_cases h42 : s=42
  · subst s;exact mid42
  by_cases h43 : s=43
  · subst s;exact mid43
  by_cases h44 : s=44
  · subst s;exact mid44
  by_cases h45 : s=45
  · subst s;exact mid45
  by_cases h46 : s=46
  · subst s;exact mid46
  by_cases h47 : s=47
  · subst s;exact mid47
  by_cases h48 : s=48
  · subst s;exact mid48
  by_cases h49 : s=49
  · subst s;exact mid49
  by_cases h50 : s=50
  · subst s;exact mid50
  by_cases h51 : s=51
  · subst s;exact mid51
  by_cases h52 : s=52
  · subst s;exact mid52
  by_cases h53 : s=53
  · subst s;exact mid53
  by_cases h54 : s=54
  · subst s;exact mid54
  by_cases h55 : s=55
  · subst s;exact mid55
  by_cases h56 : s=56
  · subst s;exact mid56
  by_cases h57 : s=57
  · subst s;exact mid57
  by_cases h58 : s=58
  · subst s;exact mid58
  have h : s=59 := by omega
  subst s;exact mid59
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
