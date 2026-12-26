/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidHighNextZone260

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem line70_179 : Range (Check 70 5100) 179 185 := fromFin (by decide +kernel)
private theorem line70_185 : Range (Check 70 5100) 185 191 := fromFin (by decide +kernel)
private theorem line70_191 : Range (Check 70 5100) 191 197 := fromFin (by decide +kernel)
private theorem line70_197 : Range (Check 70 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass70 : Area2 70 := (appendRange (appendRange line70_179 line70_185) (appendRange line70_191 line70_197))

private theorem line71_179 : Range (Check 71 5100) 179 185 := fromFin (by decide +kernel)
private theorem line71_185 : Range (Check 71 5100) 185 191 := fromFin (by decide +kernel)
private theorem line71_191 : Range (Check 71 5100) 191 197 := fromFin (by decide +kernel)
private theorem line71_197 : Range (Check 71 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass71 : Area2 71 := (appendRange (appendRange line71_179 line71_185) (appendRange line71_191 line71_197))

private theorem line72_179 : Range (Check 72 5100) 179 185 := fromFin (by decide +kernel)
private theorem line72_185 : Range (Check 72 5100) 185 191 := fromFin (by decide +kernel)
private theorem line72_191 : Range (Check 72 5100) 191 197 := fromFin (by decide +kernel)
private theorem line72_197 : Range (Check 72 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass72 : Area2 72 := (appendRange (appendRange line72_179 line72_185) (appendRange line72_191 line72_197))

private theorem line73_179 : Range (Check 73 5100) 179 185 := fromFin (by decide +kernel)
private theorem line73_185 : Range (Check 73 5100) 185 191 := fromFin (by decide +kernel)
private theorem line73_191 : Range (Check 73 5100) 191 197 := fromFin (by decide +kernel)
private theorem line73_197 : Range (Check 73 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass73 : Area2 73 := (appendRange (appendRange line73_179 line73_185) (appendRange line73_191 line73_197))

private theorem line74_179 : Range (Check 74 5100) 179 185 := fromFin (by decide +kernel)
private theorem line74_185 : Range (Check 74 5100) 185 191 := fromFin (by decide +kernel)
private theorem line74_191 : Range (Check 74 5100) 191 197 := fromFin (by decide +kernel)
private theorem line74_197 : Range (Check 74 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass74 : Area2 74 := (appendRange (appendRange line74_179 line74_185) (appendRange line74_191 line74_197))

private theorem line75_179 : Range (Check 75 5100) 179 185 := fromFin (by decide +kernel)
private theorem line75_185 : Range (Check 75 5100) 185 191 := fromFin (by decide +kernel)
private theorem line75_191 : Range (Check 75 5100) 191 197 := fromFin (by decide +kernel)
private theorem line75_197 : Range (Check 75 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass75 : Area2 75 := (appendRange (appendRange line75_179 line75_185) (appendRange line75_191 line75_197))

private theorem line76_179 : Range (Check 76 5100) 179 185 := fromFin (by decide +kernel)
private theorem line76_185 : Range (Check 76 5100) 185 191 := fromFin (by decide +kernel)
private theorem line76_191 : Range (Check 76 5100) 191 197 := fromFin (by decide +kernel)
private theorem line76_197 : Range (Check 76 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass76 : Area2 76 := (appendRange (appendRange line76_179 line76_185) (appendRange line76_191 line76_197))

private theorem line77_179 : Range (Check 77 5100) 179 185 := fromFin (by decide +kernel)
private theorem line77_185 : Range (Check 77 5100) 185 191 := fromFin (by decide +kernel)
private theorem line77_191 : Range (Check 77 5100) 191 197 := fromFin (by decide +kernel)
private theorem line77_197 : Range (Check 77 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass77 : Area2 77 := (appendRange (appendRange line77_179 line77_185) (appendRange line77_191 line77_197))

private theorem line78_179 : Range (Check 78 5100) 179 185 := fromFin (by decide +kernel)
private theorem line78_185 : Range (Check 78 5100) 185 191 := fromFin (by decide +kernel)
private theorem line78_191 : Range (Check 78 5100) 191 197 := fromFin (by decide +kernel)
private theorem line78_197 : Range (Check 78 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass78 : Area2 78 := (appendRange (appendRange line78_179 line78_185) (appendRange line78_191 line78_197))

private theorem line79_179 : Range (Check 79 5100) 179 185 := fromFin (by decide +kernel)
private theorem line79_185 : Range (Check 79 5100) 185 191 := fromFin (by decide +kernel)
private theorem line79_191 : Range (Check 79 5100) 191 197 := fromFin (by decide +kernel)
private theorem line79_197 : Range (Check 79 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass79 : Area2 79 := (appendRange (appendRange line79_179 line79_185) (appendRange line79_191 line79_197))

theorem window2_70 : Range Area2 70 80 := by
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
