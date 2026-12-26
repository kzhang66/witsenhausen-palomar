/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRayP000_M
public import WitsBenchmark.V14NewRapidHighNextZone270

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Rows60Ray
open Late
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
set_option Elab.async false
theorem goodFrom0_60 : Range Good 60 70 := by
  intro s ha hb
  by_cases h60 : s=60
  · subst s;exact good60
  by_cases h61 : s=61
  · subst s;exact good61
  by_cases h62 : s=62
  · subst s;exact good62
  by_cases h63 : s=63
  · subst s;exact good63
  by_cases h64 : s=64
  · subst s;exact good64
  by_cases h65 : s=65
  · subst s;exact good65
  by_cases h66 : s=66
  · subst s;exact good66
  by_cases h67 : s=67
  · subst s;exact good67
  by_cases h68 : s=68
  · subst s;exact good68
  have he : s=69 := by omega
  subst s;exact good69

theorem goodFrom0_70 : Range Good 70 80 := by
  intro s ha hb
  by_cases h70 : s=70
  · subst s;exact good70
  by_cases h71 : s=71
  · subst s;exact good71
  by_cases h72 : s=72
  · subst s;exact good72
  by_cases h73 : s=73
  · subst s;exact good73
  by_cases h74 : s=74
  · subst s;exact good74
  by_cases h75 : s=75
  · subst s;exact good75
  by_cases h76 : s=76
  · subst s;exact good76
  by_cases h77 : s=77
  · subst s;exact good77
  by_cases h78 : s=78
  · subst s;exact good78
  have he : s=79 := by omega
  subst s;exact good79

theorem late_stop : Range Good 60 80 := appendRange goodFrom0_60 goodFrom0_70
theorem late_zone : Range Area2 60 80 := appendRange window2_60 window2_70
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Rows60Ray
