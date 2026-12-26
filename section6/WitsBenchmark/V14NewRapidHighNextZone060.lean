/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidHighCharge

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Area0 (s : Nat) := Range (Check s 7000) 131 160

private theorem line60_131 : Range (Check 60 7000) 131 137 := fromFin (by decide +kernel)
private theorem line60_137 : Range (Check 60 7000) 137 143 := fromFin (by decide +kernel)
private theorem line60_143 : Range (Check 60 7000) 143 149 := fromFin (by decide +kernel)
private theorem line60_149 : Range (Check 60 7000) 149 155 := fromFin (by decide +kernel)
private theorem line60_155 : Range (Check 60 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass60 : Area0 60 := (appendRange (appendRange line60_131 line60_137) (appendRange line60_143 (appendRange line60_149 line60_155)))

private theorem line61_131 : Range (Check 61 7000) 131 137 := fromFin (by decide +kernel)
private theorem line61_137 : Range (Check 61 7000) 137 143 := fromFin (by decide +kernel)
private theorem line61_143 : Range (Check 61 7000) 143 149 := fromFin (by decide +kernel)
private theorem line61_149 : Range (Check 61 7000) 149 155 := fromFin (by decide +kernel)
private theorem line61_155 : Range (Check 61 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass61 : Area0 61 := (appendRange (appendRange line61_131 line61_137) (appendRange line61_143 (appendRange line61_149 line61_155)))

private theorem line62_131 : Range (Check 62 7000) 131 137 := fromFin (by decide +kernel)
private theorem line62_137 : Range (Check 62 7000) 137 143 := fromFin (by decide +kernel)
private theorem line62_143 : Range (Check 62 7000) 143 149 := fromFin (by decide +kernel)
private theorem line62_149 : Range (Check 62 7000) 149 155 := fromFin (by decide +kernel)
private theorem line62_155 : Range (Check 62 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass62 : Area0 62 := (appendRange (appendRange line62_131 line62_137) (appendRange line62_143 (appendRange line62_149 line62_155)))

private theorem line63_131 : Range (Check 63 7000) 131 137 := fromFin (by decide +kernel)
private theorem line63_137 : Range (Check 63 7000) 137 143 := fromFin (by decide +kernel)
private theorem line63_143 : Range (Check 63 7000) 143 149 := fromFin (by decide +kernel)
private theorem line63_149 : Range (Check 63 7000) 149 155 := fromFin (by decide +kernel)
private theorem line63_155 : Range (Check 63 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass63 : Area0 63 := (appendRange (appendRange line63_131 line63_137) (appendRange line63_143 (appendRange line63_149 line63_155)))

private theorem line64_131 : Range (Check 64 7000) 131 137 := fromFin (by decide +kernel)
private theorem line64_137 : Range (Check 64 7000) 137 143 := fromFin (by decide +kernel)
private theorem line64_143 : Range (Check 64 7000) 143 149 := fromFin (by decide +kernel)
private theorem line64_149 : Range (Check 64 7000) 149 155 := fromFin (by decide +kernel)
private theorem line64_155 : Range (Check 64 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass64 : Area0 64 := (appendRange (appendRange line64_131 line64_137) (appendRange line64_143 (appendRange line64_149 line64_155)))

private theorem line65_131 : Range (Check 65 7000) 131 137 := fromFin (by decide +kernel)
private theorem line65_137 : Range (Check 65 7000) 137 143 := fromFin (by decide +kernel)
private theorem line65_143 : Range (Check 65 7000) 143 149 := fromFin (by decide +kernel)
private theorem line65_149 : Range (Check 65 7000) 149 155 := fromFin (by decide +kernel)
private theorem line65_155 : Range (Check 65 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass65 : Area0 65 := (appendRange (appendRange line65_131 line65_137) (appendRange line65_143 (appendRange line65_149 line65_155)))

private theorem line66_131 : Range (Check 66 7000) 131 137 := fromFin (by decide +kernel)
private theorem line66_137 : Range (Check 66 7000) 137 143 := fromFin (by decide +kernel)
private theorem line66_143 : Range (Check 66 7000) 143 149 := fromFin (by decide +kernel)
private theorem line66_149 : Range (Check 66 7000) 149 155 := fromFin (by decide +kernel)
private theorem line66_155 : Range (Check 66 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass66 : Area0 66 := (appendRange (appendRange line66_131 line66_137) (appendRange line66_143 (appendRange line66_149 line66_155)))

private theorem line67_131 : Range (Check 67 7000) 131 137 := fromFin (by decide +kernel)
private theorem line67_137 : Range (Check 67 7000) 137 143 := fromFin (by decide +kernel)
private theorem line67_143 : Range (Check 67 7000) 143 149 := fromFin (by decide +kernel)
private theorem line67_149 : Range (Check 67 7000) 149 155 := fromFin (by decide +kernel)
private theorem line67_155 : Range (Check 67 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass67 : Area0 67 := (appendRange (appendRange line67_131 line67_137) (appendRange line67_143 (appendRange line67_149 line67_155)))

private theorem line68_131 : Range (Check 68 7000) 131 137 := fromFin (by decide +kernel)
private theorem line68_137 : Range (Check 68 7000) 137 143 := fromFin (by decide +kernel)
private theorem line68_143 : Range (Check 68 7000) 143 149 := fromFin (by decide +kernel)
private theorem line68_149 : Range (Check 68 7000) 149 155 := fromFin (by decide +kernel)
private theorem line68_155 : Range (Check 68 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass68 : Area0 68 := (appendRange (appendRange line68_131 line68_137) (appendRange line68_143 (appendRange line68_149 line68_155)))

private theorem line69_131 : Range (Check 69 7000) 131 137 := fromFin (by decide +kernel)
private theorem line69_137 : Range (Check 69 7000) 137 143 := fromFin (by decide +kernel)
private theorem line69_143 : Range (Check 69 7000) 143 149 := fromFin (by decide +kernel)
private theorem line69_149 : Range (Check 69 7000) 149 155 := fromFin (by decide +kernel)
private theorem line69_155 : Range (Check 69 7000) 155 160 := fromFin (by decide +kernel)
private theorem pass69 : Area0 69 := (appendRange (appendRange line69_131 line69_137) (appendRange line69_143 (appendRange line69_149 line69_155)))

theorem window0_60 : Range Area0 60 70 := by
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
