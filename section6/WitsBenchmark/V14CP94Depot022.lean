/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidHighCharge
public import WitsBenchmark.V14CP94Depot021_T
public import WitsBenchmark.V14CP94Depot020_T

@[expose] public section

/- V14NewRapidHighBeyond117 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_397_line117_194 : Range (Check 117 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_397_line117_200 : Range (Check 117 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_397_line117_206 : Range (Check 117 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_397_line117_212 : Range (Check 117 5450) 212 218 := fromFin (by decide +kernel)
private theorem p94_397_line117_218 : Range (Check 117 5450) 218 221 := fromFin (by decide +kernel)
private theorem p94_397_pass117 : Beyond 117 := beyond (b:=221) (by decide) (appendRange (appendRange (appendRange (appendRange p94_397_line117_194 p94_397_line117_200) p94_397_line117_206) p94_397_line117_212) p94_397_line117_218)

private theorem p94_397_line118_194 : Range (Check 118 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_397_line118_200 : Range (Check 118 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_397_line118_206 : Range (Check 118 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_397_line118_212 : Range (Check 118 5450) 212 218 := fromFin (by decide +kernel)
private theorem p94_397_line118_218 : Range (Check 118 5450) 218 221 := fromFin (by decide +kernel)
private theorem p94_397_pass118 : Beyond 118 := beyond (b:=221) (by decide) (appendRange (appendRange (appendRange (appendRange p94_397_line118_194 p94_397_line118_200) p94_397_line118_206) p94_397_line118_212) p94_397_line118_218)

private theorem p94_397_line119_194 : Range (Check 119 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_397_line119_200 : Range (Check 119 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_397_line119_206 : Range (Check 119 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_397_line119_212 : Range (Check 119 5450) 212 218 := fromFin (by decide +kernel)
private theorem p94_397_line119_218 : Range (Check 119 5450) 218 222 := fromFin (by decide +kernel)
private theorem p94_397_pass119 : Beyond 119 := beyond (b:=222) (by decide) (appendRange (appendRange (appendRange (appendRange p94_397_line119_194 p94_397_line119_200) p94_397_line119_206) p94_397_line119_212) p94_397_line119_218)

private theorem p94_397_line120_194 : Range (Check 120 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_397_line120_200 : Range (Check 120 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_397_line120_206 : Range (Check 120 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_397_line120_212 : Range (Check 120 5450) 212 218 := fromFin (by decide +kernel)
private theorem p94_397_line120_218 : Range (Check 120 5450) 218 222 := fromFin (by decide +kernel)
private theorem p94_397_pass120 : Beyond 120 := beyond (b:=222) (by decide) (appendRange (appendRange (appendRange (appendRange p94_397_line120_194 p94_397_line120_200) p94_397_line120_206) p94_397_line120_212) p94_397_line120_218)

theorem partBeyond117 : Range Beyond 117 121 := by
  intro s hs hu
  by_cases h117 : s=117
  · subst s; exact p94_397_pass117
  by_cases h118 : s=118
  · subst s; exact p94_397_pass118
  by_cases h119 : s=119
  · subst s; exact p94_397_pass119
  have h : s=120 := by omega
  subst s; exact p94_397_pass120

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighBeyond121 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_398_line121_194 : Range (Check 121 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_398_line121_200 : Range (Check 121 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_398_line121_206 : Range (Check 121 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_398_line121_212 : Range (Check 121 5450) 212 218 := fromFin (by decide +kernel)
private theorem p94_398_line121_218 : Range (Check 121 5450) 218 223 := fromFin (by decide +kernel)
private theorem p94_398_pass121 : Beyond 121 := beyond (b:=223) (by decide) (appendRange (appendRange (appendRange (appendRange p94_398_line121_194 p94_398_line121_200) p94_398_line121_206) p94_398_line121_212) p94_398_line121_218)

private theorem p94_398_line122_194 : Range (Check 122 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_398_line122_200 : Range (Check 122 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_398_line122_206 : Range (Check 122 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_398_line122_212 : Range (Check 122 5450) 212 218 := fromFin (by decide +kernel)
private theorem p94_398_line122_218 : Range (Check 122 5450) 218 223 := fromFin (by decide +kernel)
private theorem p94_398_pass122 : Beyond 122 := beyond (b:=223) (by decide) (appendRange (appendRange (appendRange (appendRange p94_398_line122_194 p94_398_line122_200) p94_398_line122_206) p94_398_line122_212) p94_398_line122_218)

private theorem p94_398_line123_194 : Range (Check 123 5450) 194 200 := fromFin (by decide +kernel)
private theorem p94_398_line123_200 : Range (Check 123 5450) 200 206 := fromFin (by decide +kernel)
private theorem p94_398_line123_206 : Range (Check 123 5450) 206 212 := fromFin (by decide +kernel)
private theorem p94_398_line123_212 : Range (Check 123 5450) 212 218 := fromFin (by decide +kernel)
private theorem p94_398_line123_218 : Range (Check 123 5450) 218 224 := fromFin (by decide +kernel)
private theorem p94_398_pass123 : Beyond 123 := beyond (b:=224) (by decide) (appendRange (appendRange (appendRange (appendRange p94_398_line123_194 p94_398_line123_200) p94_398_line123_206) p94_398_line123_212) p94_398_line123_218)

theorem partBeyond121 : Range Beyond 121 124 := by
  intro s hs hu
  by_cases h121 : s=121
  · subst s; exact p94_398_pass121
  by_cases h122 : s=122
  · subst s; exact p94_398_pass122
  have h : s=123 := by omega
  subst s; exact p94_398_pass123

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighBeyond -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

theorem allBeyond : Range Beyond 93 124 :=
  appendRange partBeyond93 (appendRange partBeyond100 (appendRange partBeyond106 (appendRange partBeyond112 (appendRange partBeyond117 (partBeyond121)))))

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighBeyondResult -/
section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Calc.Ray.Late
set_option maxHeartbeats 10000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ}
variable {m L β ξ c y w : ℝ} {next : Bool}

theorem wide_offset (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 194 ≤ j) (hn : Necessary p next s i j k m L β ξ c y w) : j ≤ i+15 := by
  have h := allBeyond s hs hn.indices.1 j hj (Calc.Ray.restrict hp hc hn)
  by_contra! hd
  have hu : j ≤ 223 := by
    have he : ∀ t : Fin 124, Calc.Ray.stop t ≤ 224 := by decide +kernel
    have ht : Calc.Ray.stop s ≤ 224 := he ⟨s,hn.indices.1⟩
    have hj' := Calc.Ray.restrict hp hc hn
    omega
  exact strip194 hp hc hs hj hu hd h hn

theorem wide_risk (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 194 ≤ j) (hn : Necessary p false s i j k m L β ξ c y w) : k < 65 := by
  by_contra! hk
  have hu := retained hp hc hn (by omega) hk
  exact not_le.mpr (hu.2.2.2.2.2.2.2 hs) (wide_offset hp hc hs hj hn)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end

/- V14NewRapidHighBefore93 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_401_line93_131 : Range (Check 93 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_401_line93_137 : Range (Check 93 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_401_line93_143 : Range (Check 93 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_401_line93_149 : Range (Check 93 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_401_line93_155 : Range (Check 93 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_401_line93_161 : Range (Check 93 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_401_line93_167 : Range (Check 93 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_401_line93_173 : Range (Check 93 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_401_line93_179 : Range (Check 93 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_401_line93_185 : Range (Check 93 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_401_line93_191 : Range (Check 93 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_401_pass93 : Before 93 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_401_line93_131 p94_401_line93_137) p94_401_line93_143) p94_401_line93_149) p94_401_line93_155) p94_401_line93_161) p94_401_line93_167) p94_401_line93_173) p94_401_line93_179) p94_401_line93_185) p94_401_line93_191)

private theorem p94_401_line94_131 : Range (Check 94 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_401_line94_137 : Range (Check 94 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_401_line94_143 : Range (Check 94 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_401_line94_149 : Range (Check 94 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_401_line94_155 : Range (Check 94 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_401_line94_161 : Range (Check 94 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_401_line94_167 : Range (Check 94 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_401_line94_173 : Range (Check 94 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_401_line94_179 : Range (Check 94 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_401_line94_185 : Range (Check 94 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_401_line94_191 : Range (Check 94 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_401_pass94 : Before 94 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_401_line94_131 p94_401_line94_137) p94_401_line94_143) p94_401_line94_149) p94_401_line94_155) p94_401_line94_161) p94_401_line94_167) p94_401_line94_173) p94_401_line94_179) p94_401_line94_185) p94_401_line94_191)

private theorem p94_401_line95_131 : Range (Check 95 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_401_line95_137 : Range (Check 95 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_401_line95_143 : Range (Check 95 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_401_line95_149 : Range (Check 95 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_401_line95_155 : Range (Check 95 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_401_line95_161 : Range (Check 95 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_401_line95_167 : Range (Check 95 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_401_line95_173 : Range (Check 95 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_401_line95_179 : Range (Check 95 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_401_line95_185 : Range (Check 95 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_401_line95_191 : Range (Check 95 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_401_pass95 : Before 95 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_401_line95_131 p94_401_line95_137) p94_401_line95_143) p94_401_line95_149) p94_401_line95_155) p94_401_line95_161) p94_401_line95_167) p94_401_line95_173) p94_401_line95_179) p94_401_line95_185) p94_401_line95_191)

theorem partBefore93 : Range Before 93 96 := by
  intro s hs hu
  by_cases h93 : s=93
  · subst s; exact p94_401_pass93
  by_cases h94 : s=94
  · subst s; exact p94_401_pass94
  have h : s=95 := by omega
  subst s; exact p94_401_pass95

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighBefore96 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_402_line96_131 : Range (Check 96 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_402_line96_137 : Range (Check 96 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_402_line96_143 : Range (Check 96 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_402_line96_149 : Range (Check 96 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_402_line96_155 : Range (Check 96 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_402_line96_161 : Range (Check 96 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_402_line96_167 : Range (Check 96 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_402_line96_173 : Range (Check 96 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_402_line96_179 : Range (Check 96 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_402_line96_185 : Range (Check 96 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_402_line96_191 : Range (Check 96 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_402_pass96 : Before 96 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_402_line96_131 p94_402_line96_137) p94_402_line96_143) p94_402_line96_149) p94_402_line96_155) p94_402_line96_161) p94_402_line96_167) p94_402_line96_173) p94_402_line96_179) p94_402_line96_185) p94_402_line96_191)

private theorem p94_402_line97_131 : Range (Check 97 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_402_line97_137 : Range (Check 97 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_402_line97_143 : Range (Check 97 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_402_line97_149 : Range (Check 97 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_402_line97_155 : Range (Check 97 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_402_line97_161 : Range (Check 97 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_402_line97_167 : Range (Check 97 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_402_line97_173 : Range (Check 97 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_402_line97_179 : Range (Check 97 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_402_line97_185 : Range (Check 97 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_402_line97_191 : Range (Check 97 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_402_pass97 : Before 97 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_402_line97_131 p94_402_line97_137) p94_402_line97_143) p94_402_line97_149) p94_402_line97_155) p94_402_line97_161) p94_402_line97_167) p94_402_line97_173) p94_402_line97_179) p94_402_line97_185) p94_402_line97_191)

private theorem p94_402_line98_131 : Range (Check 98 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_402_line98_137 : Range (Check 98 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_402_line98_143 : Range (Check 98 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_402_line98_149 : Range (Check 98 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_402_line98_155 : Range (Check 98 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_402_line98_161 : Range (Check 98 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_402_line98_167 : Range (Check 98 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_402_line98_173 : Range (Check 98 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_402_line98_179 : Range (Check 98 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_402_line98_185 : Range (Check 98 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_402_line98_191 : Range (Check 98 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_402_pass98 : Before 98 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_402_line98_131 p94_402_line98_137) p94_402_line98_143) p94_402_line98_149) p94_402_line98_155) p94_402_line98_161) p94_402_line98_167) p94_402_line98_173) p94_402_line98_179) p94_402_line98_185) p94_402_line98_191)

theorem partBefore96 : Range Before 96 99 := by
  intro s hs hu
  by_cases h96 : s=96
  · subst s; exact p94_402_pass96
  by_cases h97 : s=97
  · subst s; exact p94_402_pass97
  have h : s=98 := by omega
  subst s; exact p94_402_pass98

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighBefore99 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_403_line99_131 : Range (Check 99 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_403_line99_137 : Range (Check 99 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_403_line99_143 : Range (Check 99 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_403_line99_149 : Range (Check 99 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_403_line99_155 : Range (Check 99 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_403_line99_161 : Range (Check 99 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_403_line99_167 : Range (Check 99 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_403_line99_173 : Range (Check 99 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_403_line99_179 : Range (Check 99 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_403_line99_185 : Range (Check 99 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_403_line99_191 : Range (Check 99 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_403_pass99 : Before 99 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_403_line99_131 p94_403_line99_137) p94_403_line99_143) p94_403_line99_149) p94_403_line99_155) p94_403_line99_161) p94_403_line99_167) p94_403_line99_173) p94_403_line99_179) p94_403_line99_185) p94_403_line99_191)

private theorem p94_403_line100_131 : Range (Check 100 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_403_line100_137 : Range (Check 100 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_403_line100_143 : Range (Check 100 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_403_line100_149 : Range (Check 100 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_403_line100_155 : Range (Check 100 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_403_line100_161 : Range (Check 100 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_403_line100_167 : Range (Check 100 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_403_line100_173 : Range (Check 100 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_403_line100_179 : Range (Check 100 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_403_line100_185 : Range (Check 100 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_403_line100_191 : Range (Check 100 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_403_pass100 : Before 100 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_403_line100_131 p94_403_line100_137) p94_403_line100_143) p94_403_line100_149) p94_403_line100_155) p94_403_line100_161) p94_403_line100_167) p94_403_line100_173) p94_403_line100_179) p94_403_line100_185) p94_403_line100_191)

private theorem p94_403_line101_131 : Range (Check 101 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_403_line101_137 : Range (Check 101 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_403_line101_143 : Range (Check 101 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_403_line101_149 : Range (Check 101 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_403_line101_155 : Range (Check 101 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_403_line101_161 : Range (Check 101 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_403_line101_167 : Range (Check 101 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_403_line101_173 : Range (Check 101 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_403_line101_179 : Range (Check 101 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_403_line101_185 : Range (Check 101 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_403_line101_191 : Range (Check 101 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_403_pass101 : Before 101 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_403_line101_131 p94_403_line101_137) p94_403_line101_143) p94_403_line101_149) p94_403_line101_155) p94_403_line101_161) p94_403_line101_167) p94_403_line101_173) p94_403_line101_179) p94_403_line101_185) p94_403_line101_191)

theorem partBefore99 : Range Before 99 102 := by
  intro s hs hu
  by_cases h99 : s=99
  · subst s; exact p94_403_pass99
  by_cases h100 : s=100
  · subst s; exact p94_403_pass100
  have h : s=101 := by omega
  subst s; exact p94_403_pass101

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighBefore102 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_404_line102_131 : Range (Check 102 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_404_line102_137 : Range (Check 102 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_404_line102_143 : Range (Check 102 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_404_line102_149 : Range (Check 102 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_404_line102_155 : Range (Check 102 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_404_line102_161 : Range (Check 102 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_404_line102_167 : Range (Check 102 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_404_line102_173 : Range (Check 102 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_404_line102_179 : Range (Check 102 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_404_line102_185 : Range (Check 102 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_404_line102_191 : Range (Check 102 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_404_pass102 : Before 102 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_404_line102_131 p94_404_line102_137) p94_404_line102_143) p94_404_line102_149) p94_404_line102_155) p94_404_line102_161) p94_404_line102_167) p94_404_line102_173) p94_404_line102_179) p94_404_line102_185) p94_404_line102_191)

private theorem p94_404_line103_131 : Range (Check 103 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_404_line103_137 : Range (Check 103 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_404_line103_143 : Range (Check 103 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_404_line103_149 : Range (Check 103 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_404_line103_155 : Range (Check 103 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_404_line103_161 : Range (Check 103 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_404_line103_167 : Range (Check 103 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_404_line103_173 : Range (Check 103 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_404_line103_179 : Range (Check 103 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_404_line103_185 : Range (Check 103 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_404_line103_191 : Range (Check 103 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_404_pass103 : Before 103 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_404_line103_131 p94_404_line103_137) p94_404_line103_143) p94_404_line103_149) p94_404_line103_155) p94_404_line103_161) p94_404_line103_167) p94_404_line103_173) p94_404_line103_179) p94_404_line103_185) p94_404_line103_191)

private theorem p94_404_line104_131 : Range (Check 104 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_404_line104_137 : Range (Check 104 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_404_line104_143 : Range (Check 104 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_404_line104_149 : Range (Check 104 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_404_line104_155 : Range (Check 104 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_404_line104_161 : Range (Check 104 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_404_line104_167 : Range (Check 104 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_404_line104_173 : Range (Check 104 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_404_line104_179 : Range (Check 104 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_404_line104_185 : Range (Check 104 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_404_line104_191 : Range (Check 104 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_404_pass104 : Before 104 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_404_line104_131 p94_404_line104_137) p94_404_line104_143) p94_404_line104_149) p94_404_line104_155) p94_404_line104_161) p94_404_line104_167) p94_404_line104_173) p94_404_line104_179) p94_404_line104_185) p94_404_line104_191)

theorem partBefore102 : Range Before 102 105 := by
  intro s hs hu
  by_cases h102 : s=102
  · subst s; exact p94_404_pass102
  by_cases h103 : s=103
  · subst s; exact p94_404_pass103
  have h : s=104 := by omega
  subst s; exact p94_404_pass104

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighBefore105 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_405_line105_131 : Range (Check 105 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_405_line105_137 : Range (Check 105 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_405_line105_143 : Range (Check 105 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_405_line105_149 : Range (Check 105 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_405_line105_155 : Range (Check 105 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_405_line105_161 : Range (Check 105 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_405_line105_167 : Range (Check 105 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_405_line105_173 : Range (Check 105 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_405_line105_179 : Range (Check 105 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_405_line105_185 : Range (Check 105 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_405_line105_191 : Range (Check 105 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_405_pass105 : Before 105 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_405_line105_131 p94_405_line105_137) p94_405_line105_143) p94_405_line105_149) p94_405_line105_155) p94_405_line105_161) p94_405_line105_167) p94_405_line105_173) p94_405_line105_179) p94_405_line105_185) p94_405_line105_191)

private theorem p94_405_line106_131 : Range (Check 106 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_405_line106_137 : Range (Check 106 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_405_line106_143 : Range (Check 106 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_405_line106_149 : Range (Check 106 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_405_line106_155 : Range (Check 106 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_405_line106_161 : Range (Check 106 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_405_line106_167 : Range (Check 106 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_405_line106_173 : Range (Check 106 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_405_line106_179 : Range (Check 106 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_405_line106_185 : Range (Check 106 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_405_line106_191 : Range (Check 106 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_405_pass106 : Before 106 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_405_line106_131 p94_405_line106_137) p94_405_line106_143) p94_405_line106_149) p94_405_line106_155) p94_405_line106_161) p94_405_line106_167) p94_405_line106_173) p94_405_line106_179) p94_405_line106_185) p94_405_line106_191)

private theorem p94_405_line107_131 : Range (Check 107 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_405_line107_137 : Range (Check 107 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_405_line107_143 : Range (Check 107 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_405_line107_149 : Range (Check 107 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_405_line107_155 : Range (Check 107 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_405_line107_161 : Range (Check 107 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_405_line107_167 : Range (Check 107 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_405_line107_173 : Range (Check 107 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_405_line107_179 : Range (Check 107 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_405_line107_185 : Range (Check 107 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_405_line107_191 : Range (Check 107 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_405_pass107 : Before 107 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_405_line107_131 p94_405_line107_137) p94_405_line107_143) p94_405_line107_149) p94_405_line107_155) p94_405_line107_161) p94_405_line107_167) p94_405_line107_173) p94_405_line107_179) p94_405_line107_185) p94_405_line107_191)

theorem partBefore105 : Range Before 105 108 := by
  intro s hs hu
  by_cases h105 : s=105
  · subst s; exact p94_405_pass105
  by_cases h106 : s=106
  · subst s; exact p94_405_pass106
  have h : s=107 := by omega
  subst s; exact p94_405_pass107

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighBefore108 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_406_line108_131 : Range (Check 108 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_406_line108_137 : Range (Check 108 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_406_line108_143 : Range (Check 108 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_406_line108_149 : Range (Check 108 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_406_line108_155 : Range (Check 108 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_406_line108_161 : Range (Check 108 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_406_line108_167 : Range (Check 108 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_406_line108_173 : Range (Check 108 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_406_line108_179 : Range (Check 108 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_406_line108_185 : Range (Check 108 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_406_line108_191 : Range (Check 108 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_406_pass108 : Before 108 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_406_line108_131 p94_406_line108_137) p94_406_line108_143) p94_406_line108_149) p94_406_line108_155) p94_406_line108_161) p94_406_line108_167) p94_406_line108_173) p94_406_line108_179) p94_406_line108_185) p94_406_line108_191)

private theorem p94_406_line109_131 : Range (Check 109 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_406_line109_137 : Range (Check 109 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_406_line109_143 : Range (Check 109 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_406_line109_149 : Range (Check 109 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_406_line109_155 : Range (Check 109 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_406_line109_161 : Range (Check 109 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_406_line109_167 : Range (Check 109 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_406_line109_173 : Range (Check 109 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_406_line109_179 : Range (Check 109 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_406_line109_185 : Range (Check 109 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_406_line109_191 : Range (Check 109 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_406_pass109 : Before 109 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_406_line109_131 p94_406_line109_137) p94_406_line109_143) p94_406_line109_149) p94_406_line109_155) p94_406_line109_161) p94_406_line109_167) p94_406_line109_173) p94_406_line109_179) p94_406_line109_185) p94_406_line109_191)

private theorem p94_406_line110_131 : Range (Check 110 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_406_line110_137 : Range (Check 110 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_406_line110_143 : Range (Check 110 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_406_line110_149 : Range (Check 110 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_406_line110_155 : Range (Check 110 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_406_line110_161 : Range (Check 110 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_406_line110_167 : Range (Check 110 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_406_line110_173 : Range (Check 110 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_406_line110_179 : Range (Check 110 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_406_line110_185 : Range (Check 110 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_406_line110_191 : Range (Check 110 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_406_pass110 : Before 110 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_406_line110_131 p94_406_line110_137) p94_406_line110_143) p94_406_line110_149) p94_406_line110_155) p94_406_line110_161) p94_406_line110_167) p94_406_line110_173) p94_406_line110_179) p94_406_line110_185) p94_406_line110_191)

theorem partBefore108 : Range Before 108 111 := by
  intro s hs hu
  by_cases h108 : s=108
  · subst s; exact p94_406_pass108
  by_cases h109 : s=109
  · subst s; exact p94_406_pass109
  have h : s=110 := by omega
  subst s; exact p94_406_pass110

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighBefore111 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_407_line111_131 : Range (Check 111 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_407_line111_137 : Range (Check 111 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_407_line111_143 : Range (Check 111 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_407_line111_149 : Range (Check 111 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_407_line111_155 : Range (Check 111 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_407_line111_161 : Range (Check 111 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_407_line111_167 : Range (Check 111 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_407_line111_173 : Range (Check 111 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_407_line111_179 : Range (Check 111 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_407_line111_185 : Range (Check 111 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_407_line111_191 : Range (Check 111 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_407_pass111 : Before 111 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_407_line111_131 p94_407_line111_137) p94_407_line111_143) p94_407_line111_149) p94_407_line111_155) p94_407_line111_161) p94_407_line111_167) p94_407_line111_173) p94_407_line111_179) p94_407_line111_185) p94_407_line111_191)

private theorem p94_407_line112_131 : Range (Check 112 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_407_line112_137 : Range (Check 112 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_407_line112_143 : Range (Check 112 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_407_line112_149 : Range (Check 112 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_407_line112_155 : Range (Check 112 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_407_line112_161 : Range (Check 112 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_407_line112_167 : Range (Check 112 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_407_line112_173 : Range (Check 112 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_407_line112_179 : Range (Check 112 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_407_line112_185 : Range (Check 112 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_407_line112_191 : Range (Check 112 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_407_pass112 : Before 112 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_407_line112_131 p94_407_line112_137) p94_407_line112_143) p94_407_line112_149) p94_407_line112_155) p94_407_line112_161) p94_407_line112_167) p94_407_line112_173) p94_407_line112_179) p94_407_line112_185) p94_407_line112_191)

private theorem p94_407_line113_131 : Range (Check 113 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_407_line113_137 : Range (Check 113 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_407_line113_143 : Range (Check 113 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_407_line113_149 : Range (Check 113 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_407_line113_155 : Range (Check 113 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_407_line113_161 : Range (Check 113 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_407_line113_167 : Range (Check 113 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_407_line113_173 : Range (Check 113 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_407_line113_179 : Range (Check 113 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_407_line113_185 : Range (Check 113 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_407_line113_191 : Range (Check 113 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_407_pass113 : Before 113 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_407_line113_131 p94_407_line113_137) p94_407_line113_143) p94_407_line113_149) p94_407_line113_155) p94_407_line113_161) p94_407_line113_167) p94_407_line113_173) p94_407_line113_179) p94_407_line113_185) p94_407_line113_191)

theorem partBefore111 : Range Before 111 114 := by
  intro s hs hu
  by_cases h111 : s=111
  · subst s; exact p94_407_pass111
  by_cases h112 : s=112
  · subst s; exact p94_407_pass112
  have h : s=113 := by omega
  subst s; exact p94_407_pass113

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighBefore114 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_408_line114_131 : Range (Check 114 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_408_line114_137 : Range (Check 114 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_408_line114_143 : Range (Check 114 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_408_line114_149 : Range (Check 114 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_408_line114_155 : Range (Check 114 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_408_line114_161 : Range (Check 114 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_408_line114_167 : Range (Check 114 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_408_line114_173 : Range (Check 114 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_408_line114_179 : Range (Check 114 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_408_line114_185 : Range (Check 114 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_408_line114_191 : Range (Check 114 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_408_pass114 : Before 114 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_408_line114_131 p94_408_line114_137) p94_408_line114_143) p94_408_line114_149) p94_408_line114_155) p94_408_line114_161) p94_408_line114_167) p94_408_line114_173) p94_408_line114_179) p94_408_line114_185) p94_408_line114_191)

private theorem p94_408_line115_131 : Range (Check 115 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_408_line115_137 : Range (Check 115 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_408_line115_143 : Range (Check 115 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_408_line115_149 : Range (Check 115 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_408_line115_155 : Range (Check 115 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_408_line115_161 : Range (Check 115 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_408_line115_167 : Range (Check 115 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_408_line115_173 : Range (Check 115 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_408_line115_179 : Range (Check 115 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_408_line115_185 : Range (Check 115 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_408_line115_191 : Range (Check 115 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_408_pass115 : Before 115 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_408_line115_131 p94_408_line115_137) p94_408_line115_143) p94_408_line115_149) p94_408_line115_155) p94_408_line115_161) p94_408_line115_167) p94_408_line115_173) p94_408_line115_179) p94_408_line115_185) p94_408_line115_191)

private theorem p94_408_line116_131 : Range (Check 116 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_408_line116_137 : Range (Check 116 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_408_line116_143 : Range (Check 116 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_408_line116_149 : Range (Check 116 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_408_line116_155 : Range (Check 116 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_408_line116_161 : Range (Check 116 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_408_line116_167 : Range (Check 116 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_408_line116_173 : Range (Check 116 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_408_line116_179 : Range (Check 116 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_408_line116_185 : Range (Check 116 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_408_line116_191 : Range (Check 116 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_408_pass116 : Before 116 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_408_line116_131 p94_408_line116_137) p94_408_line116_143) p94_408_line116_149) p94_408_line116_155) p94_408_line116_161) p94_408_line116_167) p94_408_line116_173) p94_408_line116_179) p94_408_line116_185) p94_408_line116_191)

theorem partBefore114 : Range Before 114 117 := by
  intro s hs hu
  by_cases h114 : s=114
  · subst s; exact p94_408_pass114
  by_cases h115 : s=115
  · subst s; exact p94_408_pass115
  have h : s=116 := by omega
  subst s; exact p94_408_pass116

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighBefore117 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_409_line117_131 : Range (Check 117 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_409_line117_137 : Range (Check 117 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_409_line117_143 : Range (Check 117 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_409_line117_149 : Range (Check 117 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_409_line117_155 : Range (Check 117 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_409_line117_161 : Range (Check 117 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_409_line117_167 : Range (Check 117 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_409_line117_173 : Range (Check 117 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_409_line117_179 : Range (Check 117 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_409_line117_185 : Range (Check 117 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_409_line117_191 : Range (Check 117 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_409_pass117 : Before 117 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_409_line117_131 p94_409_line117_137) p94_409_line117_143) p94_409_line117_149) p94_409_line117_155) p94_409_line117_161) p94_409_line117_167) p94_409_line117_173) p94_409_line117_179) p94_409_line117_185) p94_409_line117_191)

private theorem p94_409_line118_131 : Range (Check 118 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_409_line118_137 : Range (Check 118 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_409_line118_143 : Range (Check 118 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_409_line118_149 : Range (Check 118 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_409_line118_155 : Range (Check 118 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_409_line118_161 : Range (Check 118 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_409_line118_167 : Range (Check 118 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_409_line118_173 : Range (Check 118 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_409_line118_179 : Range (Check 118 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_409_line118_185 : Range (Check 118 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_409_line118_191 : Range (Check 118 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_409_pass118 : Before 118 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_409_line118_131 p94_409_line118_137) p94_409_line118_143) p94_409_line118_149) p94_409_line118_155) p94_409_line118_161) p94_409_line118_167) p94_409_line118_173) p94_409_line118_179) p94_409_line118_185) p94_409_line118_191)

private theorem p94_409_line119_131 : Range (Check 119 7000) 131 137 := fromFin (by decide +kernel)
private theorem p94_409_line119_137 : Range (Check 119 7000) 137 143 := fromFin (by decide +kernel)
private theorem p94_409_line119_143 : Range (Check 119 7000) 143 149 := fromFin (by decide +kernel)
private theorem p94_409_line119_149 : Range (Check 119 7000) 149 155 := fromFin (by decide +kernel)
private theorem p94_409_line119_155 : Range (Check 119 7000) 155 161 := fromFin (by decide +kernel)
private theorem p94_409_line119_161 : Range (Check 119 7000) 161 167 := fromFin (by decide +kernel)
private theorem p94_409_line119_167 : Range (Check 119 7000) 167 173 := fromFin (by decide +kernel)
private theorem p94_409_line119_173 : Range (Check 119 7000) 173 179 := fromFin (by decide +kernel)
private theorem p94_409_line119_179 : Range (Check 119 7000) 179 185 := fromFin (by decide +kernel)
private theorem p94_409_line119_185 : Range (Check 119 7000) 185 191 := fromFin (by decide +kernel)
private theorem p94_409_line119_191 : Range (Check 119 7000) 191 194 := fromFin (by decide +kernel)
private theorem p94_409_pass119 : Before 119 := (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange (appendRange p94_409_line119_131 p94_409_line119_137) p94_409_line119_143) p94_409_line119_149) p94_409_line119_155) p94_409_line119_161) p94_409_line119_167) p94_409_line119_173) p94_409_line119_179) p94_409_line119_185) p94_409_line119_191)

theorem partBefore117 : Range Before 117 120 := by
  intro s hs hu
  by_cases h117 : s=117
  · subst s; exact p94_409_pass117
  by_cases h118 : s=118
  · subst s; exact p94_409_pass118
  have h : s=119 := by omega
  subst s; exact p94_409_pass119

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end
