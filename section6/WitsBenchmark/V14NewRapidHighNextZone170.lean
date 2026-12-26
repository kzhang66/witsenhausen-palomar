/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidHighNextZone160

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem line70_160 : Range (Check 70 5450) 160 166 := fromFin (by decide +kernel)
private theorem line70_166 : Range (Check 70 5450) 166 172 := fromFin (by decide +kernel)
private theorem line70_172 : Range (Check 70 5450) 172 178 := fromFin (by decide +kernel)
private theorem line70_178 : Range (Check 70 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass70 : Area1 70 := (appendRange (appendRange line70_160 line70_166) (appendRange line70_172 line70_178))

private theorem line71_160 : Range (Check 71 5450) 160 166 := fromFin (by decide +kernel)
private theorem line71_166 : Range (Check 71 5450) 166 172 := fromFin (by decide +kernel)
private theorem line71_172 : Range (Check 71 5450) 172 178 := fromFin (by decide +kernel)
private theorem line71_178 : Range (Check 71 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass71 : Area1 71 := (appendRange (appendRange line71_160 line71_166) (appendRange line71_172 line71_178))

private theorem line72_160 : Range (Check 72 5450) 160 166 := fromFin (by decide +kernel)
private theorem line72_166 : Range (Check 72 5450) 166 172 := fromFin (by decide +kernel)
private theorem line72_172 : Range (Check 72 5450) 172 178 := fromFin (by decide +kernel)
private theorem line72_178 : Range (Check 72 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass72 : Area1 72 := (appendRange (appendRange line72_160 line72_166) (appendRange line72_172 line72_178))

private theorem line73_160 : Range (Check 73 5450) 160 166 := fromFin (by decide +kernel)
private theorem line73_166 : Range (Check 73 5450) 166 172 := fromFin (by decide +kernel)
private theorem line73_172 : Range (Check 73 5450) 172 178 := fromFin (by decide +kernel)
private theorem line73_178 : Range (Check 73 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass73 : Area1 73 := (appendRange (appendRange line73_160 line73_166) (appendRange line73_172 line73_178))

private theorem line74_160 : Range (Check 74 5450) 160 166 := fromFin (by decide +kernel)
private theorem line74_166 : Range (Check 74 5450) 166 172 := fromFin (by decide +kernel)
private theorem line74_172 : Range (Check 74 5450) 172 178 := fromFin (by decide +kernel)
private theorem line74_178 : Range (Check 74 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass74 : Area1 74 := (appendRange (appendRange line74_160 line74_166) (appendRange line74_172 line74_178))

private theorem line75_160 : Range (Check 75 5450) 160 166 := fromFin (by decide +kernel)
private theorem line75_166 : Range (Check 75 5450) 166 172 := fromFin (by decide +kernel)
private theorem line75_172 : Range (Check 75 5450) 172 178 := fromFin (by decide +kernel)
private theorem line75_178 : Range (Check 75 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass75 : Area1 75 := (appendRange (appendRange line75_160 line75_166) (appendRange line75_172 line75_178))

private theorem line76_160 : Range (Check 76 5450) 160 166 := fromFin (by decide +kernel)
private theorem line76_166 : Range (Check 76 5450) 166 172 := fromFin (by decide +kernel)
private theorem line76_172 : Range (Check 76 5450) 172 178 := fromFin (by decide +kernel)
private theorem line76_178 : Range (Check 76 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass76 : Area1 76 := (appendRange (appendRange line76_160 line76_166) (appendRange line76_172 line76_178))

private theorem line77_160 : Range (Check 77 5450) 160 166 := fromFin (by decide +kernel)
private theorem line77_166 : Range (Check 77 5450) 166 172 := fromFin (by decide +kernel)
private theorem line77_172 : Range (Check 77 5450) 172 178 := fromFin (by decide +kernel)
private theorem line77_178 : Range (Check 77 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass77 : Area1 77 := (appendRange (appendRange line77_160 line77_166) (appendRange line77_172 line77_178))

private theorem line78_160 : Range (Check 78 5450) 160 166 := fromFin (by decide +kernel)
private theorem line78_166 : Range (Check 78 5450) 166 172 := fromFin (by decide +kernel)
private theorem line78_172 : Range (Check 78 5450) 172 178 := fromFin (by decide +kernel)
private theorem line78_178 : Range (Check 78 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass78 : Area1 78 := (appendRange (appendRange line78_160 line78_166) (appendRange line78_172 line78_178))

private theorem line79_160 : Range (Check 79 5450) 160 166 := fromFin (by decide +kernel)
private theorem line79_166 : Range (Check 79 5450) 166 172 := fromFin (by decide +kernel)
private theorem line79_172 : Range (Check 79 5450) 172 178 := fromFin (by decide +kernel)
private theorem line79_178 : Range (Check 79 5450) 178 179 := fromFin (by decide +kernel)
private theorem pass79 : Area1 79 := (appendRange (appendRange line79_160 line79_166) (appendRange line79_172 line79_178))

theorem window1_70 : Range Area1 70 80 := by
  intro s hs hu
  by_cases h70 : s=70
  · subst s; exact pass70
  by_cases h71 : s=71
  · subst s; exact pass71
  by_cases h72 : s=72
  · subst s; exact pass72
  by_cases h73 : s=73
  · subst s; exact pass73
  by_cases h74 : s=74
  · subst s; exact pass74
  by_cases h75 : s=75
  · subst s; exact pass75
  by_cases h76 : s=76
  · subst s; exact pass76
  by_cases h77 : s=77
  · subst s; exact pass77
  by_cases h78 : s=78
  · subst s; exact pass78
  have he : s=79 := by omega
  subst s; exact pass79
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
