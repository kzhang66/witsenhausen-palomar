/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidHighCharge

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Area2 (s : Nat) := Range (Check s 5100) 179 201

private theorem line60_179 : Range (Check 60 5100) 179 185 := fromFin (by decide +kernel)
private theorem line60_185 : Range (Check 60 5100) 185 191 := fromFin (by decide +kernel)
private theorem line60_191 : Range (Check 60 5100) 191 197 := fromFin (by decide +kernel)
private theorem line60_197 : Range (Check 60 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass60 : Area2 60 := (appendRange (appendRange line60_179 line60_185) (appendRange line60_191 line60_197))

private theorem line61_179 : Range (Check 61 5100) 179 185 := fromFin (by decide +kernel)
private theorem line61_185 : Range (Check 61 5100) 185 191 := fromFin (by decide +kernel)
private theorem line61_191 : Range (Check 61 5100) 191 197 := fromFin (by decide +kernel)
private theorem line61_197 : Range (Check 61 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass61 : Area2 61 := (appendRange (appendRange line61_179 line61_185) (appendRange line61_191 line61_197))

private theorem line62_179 : Range (Check 62 5100) 179 185 := fromFin (by decide +kernel)
private theorem line62_185 : Range (Check 62 5100) 185 191 := fromFin (by decide +kernel)
private theorem line62_191 : Range (Check 62 5100) 191 197 := fromFin (by decide +kernel)
private theorem line62_197 : Range (Check 62 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass62 : Area2 62 := (appendRange (appendRange line62_179 line62_185) (appendRange line62_191 line62_197))

private theorem line63_179 : Range (Check 63 5100) 179 185 := fromFin (by decide +kernel)
private theorem line63_185 : Range (Check 63 5100) 185 191 := fromFin (by decide +kernel)
private theorem line63_191 : Range (Check 63 5100) 191 197 := fromFin (by decide +kernel)
private theorem line63_197 : Range (Check 63 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass63 : Area2 63 := (appendRange (appendRange line63_179 line63_185) (appendRange line63_191 line63_197))

private theorem line64_179 : Range (Check 64 5100) 179 185 := fromFin (by decide +kernel)
private theorem line64_185 : Range (Check 64 5100) 185 191 := fromFin (by decide +kernel)
private theorem line64_191 : Range (Check 64 5100) 191 197 := fromFin (by decide +kernel)
private theorem line64_197 : Range (Check 64 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass64 : Area2 64 := (appendRange (appendRange line64_179 line64_185) (appendRange line64_191 line64_197))

private theorem line65_179 : Range (Check 65 5100) 179 185 := fromFin (by decide +kernel)
private theorem line65_185 : Range (Check 65 5100) 185 191 := fromFin (by decide +kernel)
private theorem line65_191 : Range (Check 65 5100) 191 197 := fromFin (by decide +kernel)
private theorem line65_197 : Range (Check 65 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass65 : Area2 65 := (appendRange (appendRange line65_179 line65_185) (appendRange line65_191 line65_197))

private theorem line66_179 : Range (Check 66 5100) 179 185 := fromFin (by decide +kernel)
private theorem line66_185 : Range (Check 66 5100) 185 191 := fromFin (by decide +kernel)
private theorem line66_191 : Range (Check 66 5100) 191 197 := fromFin (by decide +kernel)
private theorem line66_197 : Range (Check 66 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass66 : Area2 66 := (appendRange (appendRange line66_179 line66_185) (appendRange line66_191 line66_197))

private theorem line67_179 : Range (Check 67 5100) 179 185 := fromFin (by decide +kernel)
private theorem line67_185 : Range (Check 67 5100) 185 191 := fromFin (by decide +kernel)
private theorem line67_191 : Range (Check 67 5100) 191 197 := fromFin (by decide +kernel)
private theorem line67_197 : Range (Check 67 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass67 : Area2 67 := (appendRange (appendRange line67_179 line67_185) (appendRange line67_191 line67_197))

private theorem line68_179 : Range (Check 68 5100) 179 185 := fromFin (by decide +kernel)
private theorem line68_185 : Range (Check 68 5100) 185 191 := fromFin (by decide +kernel)
private theorem line68_191 : Range (Check 68 5100) 191 197 := fromFin (by decide +kernel)
private theorem line68_197 : Range (Check 68 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass68 : Area2 68 := (appendRange (appendRange line68_179 line68_185) (appendRange line68_191 line68_197))

private theorem line69_179 : Range (Check 69 5100) 179 185 := fromFin (by decide +kernel)
private theorem line69_185 : Range (Check 69 5100) 185 191 := fromFin (by decide +kernel)
private theorem line69_191 : Range (Check 69 5100) 191 197 := fromFin (by decide +kernel)
private theorem line69_197 : Range (Check 69 5100) 197 201 := fromFin (by decide +kernel)
private theorem pass69 : Area2 69 := (appendRange (appendRange line69_179 line69_185) (appendRange line69_191 line69_197))

theorem window2_60 : Range Area2 60 70 := by
  intro s hs hu
  by_cases h60 : s=60
  · subst s; exact pass60
  by_cases h61 : s=61
  · subst s; exact pass61
  by_cases h62 : s=62
  · subst s; exact pass62
  by_cases h63 : s=63
  · subst s; exact pass63
  by_cases h64 : s=64
  · subst s; exact pass64
  by_cases h65 : s=65
  · subst s; exact pass65
  by_cases h66 : s=66
  · subst s; exact pass66
  by_cases h67 : s=67
  · subst s; exact pass67
  by_cases h68 : s=68
  · subst s; exact pass68
  have he : s=69 := by omega
  subst s; exact pass69
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
