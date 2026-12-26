/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBoundCover
public import WitsBenchmark.PracPanel000_M
public import WitsBenchmark.PracPanel016_M
public import WitsBenchmark.PracPanel032_M
public import WitsBenchmark.PracPanel038
public import WitsBenchmark.PracPanel043_M
public import WitsBenchmark.PracPanel046
public import WitsBenchmark.PracPanel049_M
public import WitsBenchmark.PracPanel058_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

theorem region0 : Incoming 0 0 900000 :=
  (unite (i:=0) (n:=0) (j:=700000) (k:=900000) (unite (i:=0) (n:=0) (j:=575000) (k:=700000) (unite (i:=0) (n:=0) (j:=300000) (k:=575000) (direct (v:=datum0) (n:=0) checked0)
      (unite (i:=300000) (n:=0) (j:=500000) (k:=575000) (direct (v:=datum1) (n:=0) checked1)
      (direct (v:=datum2) (n:=0) checked2)))
      (unite (i:=575000) (n:=0) (j:=612500) (k:=700000) (direct (v:=datum3) (n:=0) checked3)
      (unite (i:=612500) (n:=0) (j:=650000) (k:=700000) (direct (v:=datum4) (n:=0) checked4)
      (direct (v:=datum5) (n:=0) checked5))))
      (unite (i:=700000) (n:=0) (j:=775000) (k:=900000) (unite (i:=700000) (n:=0) (j:=725000) (k:=775000) (direct (v:=datum6) (n:=0) checked6)
      (unite (i:=725000) (n:=0) (j:=750000) (k:=775000) (direct (v:=datum7) (n:=0) checked7)
      (direct (v:=datum8) (n:=0) checked8)))
      (unite (i:=775000) (n:=0) (j:=800000) (k:=900000) (direct (v:=datum9) (n:=0) checked9)
      (unite (i:=800000) (n:=0) (j:=850000) (k:=900000) (direct (v:=datum10) (n:=0) checked10)
      (direct (v:=datum11) (n:=0) checked11)))))

theorem region1 : Incoming 1 150000 540000 :=
  (unite (i:=150000) (n:=1) (j:=296250) (k:=540000) (unite (i:=150000) (n:=1) (j:=223125) (k:=296250) (unite (i:=150000) (n:=1) (j:=174375) (k:=223125) (direct (v:=datum12) (n:=1) checked12)
      (unite (i:=174375) (n:=1) (j:=198750) (k:=223125) (direct (v:=datum13) (n:=1) checked13)
      (direct (v:=datum14) (n:=1) checked14)))
      (unite (i:=223125) (n:=1) (j:=247500) (k:=296250) (direct (v:=datum15) (n:=1) checked15)
      (unite (i:=247500) (n:=1) (j:=271875) (k:=296250) (direct (v:=datum16) (n:=1) checked16)
      (direct (v:=datum17) (n:=1) checked17))))
      (unite (i:=296250) (n:=1) (j:=393750) (k:=540000) (unite (i:=296250) (n:=1) (j:=320625) (k:=393750) (direct (v:=datum18) (n:=1) checked18)
      (unite (i:=320625) (n:=1) (j:=345000) (k:=393750) (direct (v:=datum19) (n:=1) checked19)
      (direct (v:=datum20) (n:=1) checked20)))
      (unite (i:=393750) (n:=1) (j:=442500) (k:=540000) (direct (v:=datum21) (n:=1) checked21)
      (unite (i:=442500) (n:=1) (j:=491250) (k:=540000) (direct (v:=datum22) (n:=1) checked22)
      (direct (v:=datum23) (n:=1) checked23)))))

theorem region2 : Incoming 2 540000 600000 :=
  (unite (i:=540000) (n:=2) (j:=570000) (k:=600000) (direct (v:=datum24) (n:=2) checked24)
      (direct (v:=datum25) (n:=2) checked25))

theorem region3 : Incoming 3 600000 900000 :=
  (unite (i:=600000) (n:=3) (j:=750000) (k:=900000) (unite (i:=600000) (n:=3) (j:=675000) (k:=750000) (direct (v:=datum26) (n:=3) checked26)
      (direct (v:=datum27) (n:=3) checked27))
      (unite (i:=750000) (n:=3) (j:=825000) (k:=900000) (direct (v:=datum28) (n:=3) checked28)
      (direct (v:=datum29) (n:=3) checked29)))

theorem region4 : Incoming 4 900000 2550000 :=
  (unite (i:=900000) (n:=4) (j:=1925000) (k:=2550000) (unite (i:=900000) (n:=4) (j:=1490000) (k:=1925000) (unite (i:=900000) (n:=4) (j:=1170000) (k:=1490000) (unite (i:=900000) (n:=4) (j:=990000) (k:=1170000) (unite (i:=900000) (n:=4) (j:=945000) (k:=990000) (direct (v:=datum30) (n:=4) checked30)
      (direct (v:=datum31) (n:=4) checked31))
      (unite (i:=990000) (n:=4) (j:=1080000) (k:=1170000) (direct (v:=datum32) (n:=4) checked32)
      (direct (v:=datum33) (n:=4) checked33)))
      (unite (i:=1170000) (n:=4) (j:=1320000) (k:=1490000) (unite (i:=1170000) (n:=4) (j:=1260000) (k:=1320000) (direct (v:=datum34) (n:=4) checked34)
      (direct (v:=datum35) (n:=4) checked35))
      (unite (i:=1320000) (n:=4) (j:=1380000) (k:=1490000) (direct (v:=datum36) (n:=4) checked36)
      (unite (i:=1380000) (n:=4) (j:=1435000) (k:=1490000) (direct (v:=datum37) (n:=4) checked37)
      (direct (v:=datum38) (n:=4) checked38)))))
      (unite (i:=1490000) (n:=4) (j:=1670000) (k:=1925000) (unite (i:=1490000) (n:=4) (j:=1555000) (k:=1670000) (unite (i:=1490000) (n:=4) (j:=1522500) (k:=1555000) (direct (v:=datum39) (n:=4) checked39)
      (direct (v:=datum40) (n:=4) checked40))
      (unite (i:=1555000) (n:=4) (j:=1587500) (k:=1670000) (direct (v:=datum41) (n:=4) checked41)
      (unite (i:=1587500) (n:=4) (j:=1620000) (k:=1670000) (direct (v:=datum42) (n:=4) checked42)
      (direct (v:=datum43) (n:=4) checked43))))
      (unite (i:=1670000) (n:=4) (j:=1770000) (k:=1925000) (unite (i:=1670000) (n:=4) (j:=1720000) (k:=1770000) (direct (v:=datum44) (n:=4) checked44)
      (direct (v:=datum45) (n:=4) checked45))
      (unite (i:=1770000) (n:=4) (j:=1820000) (k:=1925000) (direct (v:=datum46) (n:=4) checked46)
      (unite (i:=1820000) (n:=4) (j:=1872500) (k:=1925000) (direct (v:=datum47) (n:=4) checked47)
      (direct (v:=datum48) (n:=4) checked48))))))
      (unite (i:=1925000) (n:=4) (j:=2327500) (k:=2550000) (unite (i:=1925000) (n:=4) (j:=2115000) (k:=2327500) (unite (i:=1925000) (n:=4) (j:=2003750) (k:=2115000) (unite (i:=1925000) (n:=4) (j:=1977500) (k:=2003750) (direct (v:=datum49) (n:=4) checked49)
      (direct (v:=datum50) (n:=4) checked50))
      (unite (i:=2003750) (n:=4) (j:=2030000) (k:=2115000) (direct (v:=datum51) (n:=4) checked51)
      (unite (i:=2030000) (n:=4) (j:=2072500) (k:=2115000) (direct (v:=datum52) (n:=4) checked52)
      (direct (v:=datum53) (n:=4) checked53))))
      (unite (i:=2115000) (n:=4) (j:=2200000) (k:=2327500) (unite (i:=2115000) (n:=4) (j:=2157500) (k:=2200000) (direct (v:=datum54) (n:=4) checked54)
      (direct (v:=datum55) (n:=4) checked55))
      (unite (i:=2200000) (n:=4) (j:=2242500) (k:=2327500) (direct (v:=datum56) (n:=4) checked56)
      (unite (i:=2242500) (n:=4) (j:=2285000) (k:=2327500) (direct (v:=datum57) (n:=4) checked57)
      (direct (v:=datum58) (n:=4) checked58)))))
      (unite (i:=2327500) (n:=4) (j:=2460000) (k:=2550000) (unite (i:=2327500) (n:=4) (j:=2392500) (k:=2460000) (unite (i:=2327500) (n:=4) (j:=2370000) (k:=2392500) (direct (v:=datum59) (n:=4) checked59)
      (direct (v:=datum60) (n:=4) checked60))
      (unite (i:=2392500) (n:=4) (j:=2415000) (k:=2460000) (direct (v:=datum61) (n:=4) checked61)
      (unite (i:=2415000) (n:=4) (j:=2437500) (k:=2460000) (direct (v:=datum62) (n:=4) checked62)
      (direct (v:=datum63) (n:=4) checked63))))
      (unite (i:=2460000) (n:=4) (j:=2505000) (k:=2550000) (unite (i:=2460000) (n:=4) (j:=2482500) (k:=2505000) (direct (v:=datum64) (n:=4) checked64)
      (direct (v:=datum65) (n:=4) checked65))
      (unite (i:=2505000) (n:=4) (j:=2527500) (k:=2550000) (direct (v:=datum66) (n:=4) checked66)
      (unite (i:=2527500) (n:=4) (j:=2538750) (k:=2550000) (direct (v:=datum67) (n:=4) checked67)
      (direct (v:=datum68) (n:=4) checked68)))))))

end Wits.Gaussian.Local.Low.Probe
