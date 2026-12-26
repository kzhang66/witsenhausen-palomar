/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.WarmReplayGeoAudit
public import WitsBenchmark.V14GeoBarePart0329
public import WitsBenchmark.WarmReplayAffine_T

@[expose] public section

-- V14GeoAdoptFinal 56598a16b4d84dcaa455fea307736ac2b6266cfdf6609cc5901bf8a50388c46a
section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500
variable {p : Parameters}

theorem goodRegion0 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt0) :=
  adopt_good hp Bare.checkRegion0

theorem goodRegion1 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt1) :=
  adopt_good hp Bare.checkRegion1

theorem goodRegion2 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt2) :=
  join_tree 2 (adopt_combined Bare.checkMerge2) (goodRegion0 hp) (goodRegion1 hp)

theorem goodRegion3 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt3) :=
  adopt_good hp Bare.checkRegion3

theorem goodRegion4 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt4) :=
  adopt_good hp Bare.checkRegion4

theorem goodRegion5 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt5) :=
  join_tree 4 (adopt_combined Bare.checkMerge5) (goodRegion3 hp) (goodRegion4 hp)

theorem goodRegion6 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt6) :=
  adopt_good hp Bare.checkRegion6

theorem goodRegion7 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt7) :=
  adopt_good hp Bare.checkRegion7

theorem goodRegion8 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt8) :=
  adopt_good hp Bare.checkRegion8

theorem goodRegion9 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt9) :=
  adopt_good hp Bare.checkRegion9

theorem goodRegion10 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt10) :=
  adopt_good hp Bare.checkRegion10

theorem goodRegion11 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt11) :=
  join_tree 2 (adopt_combined Bare.checkMerge11) (goodRegion9 hp) (goodRegion10 hp)

theorem goodRegion12 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt12) :=
  join_tree 3 (adopt_combined Bare.checkMerge12) (goodRegion8 hp) (goodRegion11 hp)

theorem goodRegion13 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt13) :=
  adopt_good hp Bare.checkRegion13

theorem goodRegion14 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt14) :=
  adopt_good hp Bare.checkRegion14

theorem goodRegion15 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt15) :=
  join_tree 3 (adopt_combined Bare.checkMerge15) (goodRegion13 hp) (goodRegion14 hp)

theorem goodRegion16 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt16) :=
  join_tree 4 (adopt_combined Bare.checkMerge16) (goodRegion12 hp) (goodRegion15 hp)

theorem goodRegion17 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt17) :=
  adopt_good hp Bare.checkRegion17

theorem goodRegion18 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt18) :=
  join_tree 1 (adopt_combined Bare.checkMerge18) (goodRegion16 hp) (goodRegion17 hp)

theorem goodRegion19 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt19) :=
  adopt_good hp Bare.checkRegion19

theorem goodRegion20 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt20) :=
  adopt_good hp Bare.checkRegion20

theorem goodRegion21 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt21) :=
  adopt_good hp Bare.checkRegion21

theorem goodRegion22 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt22) :=
  join_tree 3 (adopt_combined Bare.checkMerge22) (goodRegion20 hp) (goodRegion21 hp)

theorem goodRegion23 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt23) :=
  join_tree 4 (adopt_combined Bare.checkMerge23) (goodRegion19 hp) (goodRegion22 hp)

theorem goodRegion24 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt24) :=
  adopt_good hp Bare.checkRegion24

theorem goodRegion25 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt25) :=
  join_tree 2 (adopt_combined Bare.checkMerge25) (goodRegion23 hp) (goodRegion24 hp)

theorem goodRegion26 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt26) :=
  adopt_good hp Bare.checkRegion26

theorem goodRegion27 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt27) :=
  join_tree 1 (adopt_combined Bare.checkMerge27) (goodRegion25 hp) (goodRegion26 hp)

theorem goodRegion28 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt28) :=
  join_tree 2 (adopt_combined Bare.checkMerge28) (goodRegion18 hp) (goodRegion27 hp)

theorem goodRegion29 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt29) :=
  join_tree 3 (adopt_combined Bare.checkMerge29) (goodRegion7 hp) (goodRegion28 hp)

theorem goodRegion30 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt30) :=
  join_tree 4 (adopt_combined Bare.checkMerge30) (goodRegion6 hp) (goodRegion29 hp)

theorem goodRegion31 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt31) :=
  join_tree 2 (adopt_combined Bare.checkMerge31) (goodRegion5 hp) (goodRegion30 hp)

theorem goodRegion32 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt32) :=
  join_tree 3 (adopt_combined Bare.checkMerge32) (goodRegion2 hp) (goodRegion31 hp)

theorem goodRegion33 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt33) :=
  adopt_good hp Bare.checkRegion33

theorem goodRegion34 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt34) :=
  adopt_good hp Bare.checkRegion34

theorem goodRegion35 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt35) :=
  adopt_good hp Bare.checkRegion35

theorem goodRegion36 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt36) :=
  adopt_good hp Bare.checkRegion36

theorem goodRegion37 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt37) :=
  adopt_good hp Bare.checkRegion37

theorem goodRegion38 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt38) :=
  adopt_good hp Bare.checkRegion38

theorem goodRegion39 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt39) :=
  join_tree 3 (adopt_combined Bare.checkMerge39) (goodRegion37 hp) (goodRegion38 hp)

theorem goodRegion40 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt40) :=
  adopt_good hp Bare.checkRegion40

theorem goodRegion41 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt41) :=
  join_tree 4 (adopt_combined Bare.checkMerge41) (goodRegion39 hp) (goodRegion40 hp)

theorem goodRegion42 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt42) :=
  adopt_good hp Bare.checkRegion42

theorem goodRegion43 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt43) :=
  join_tree 2 (adopt_combined Bare.checkMerge43) (goodRegion41 hp) (goodRegion42 hp)

theorem goodRegion44 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt44) :=
  adopt_good hp Bare.checkRegion44

theorem goodRegion45 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt45) :=
  join_tree 1 (adopt_combined Bare.checkMerge45) (goodRegion43 hp) (goodRegion44 hp)

theorem goodRegion46 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt46) :=
  join_tree 2 (adopt_combined Bare.checkMerge46) (goodRegion36 hp) (goodRegion45 hp)

theorem goodRegion47 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt47) :=
  join_tree 3 (adopt_combined Bare.checkMerge47) (goodRegion35 hp) (goodRegion46 hp)

theorem goodRegion48 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt48) :=
  adopt_good hp Bare.checkRegion48

theorem goodRegion49 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt49) :=
  join_tree 4 (adopt_combined Bare.checkMerge49) (goodRegion47 hp) (goodRegion48 hp)

theorem goodRegion50 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt50) :=
  join_tree 2 (adopt_combined Bare.checkMerge50) (goodRegion34 hp) (goodRegion49 hp)

theorem goodRegion51 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt51) :=
  join_tree 3 (adopt_combined Bare.checkMerge51) (goodRegion33 hp) (goodRegion50 hp)

theorem goodRegion52 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt52) :=
  join_tree 4 (adopt_combined Bare.checkMerge52) (goodRegion32 hp) (goodRegion51 hp)

theorem goodRegion53 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt53) :=
  adopt_good hp Bare.checkRegion53

theorem goodRegion54 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt54) :=
  adopt_good hp Bare.checkRegion54

theorem goodRegion55 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt55) :=
  adopt_good hp Bare.checkRegion55

theorem goodRegion56 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt56) :=
  adopt_good hp Bare.checkRegion56

theorem goodRegion57 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt57) :=
  adopt_good hp Bare.checkRegion57

theorem goodRegion58 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt58) :=
  join_tree 3 (adopt_combined Bare.checkMerge58) (goodRegion56 hp) (goodRegion57 hp)

theorem goodRegion59 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt59) :=
  join_tree 4 (adopt_combined Bare.checkMerge59) (goodRegion55 hp) (goodRegion58 hp)

theorem goodRegion60 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt60) :=
  adopt_good hp Bare.checkRegion60

theorem goodRegion61 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt61) :=
  join_tree 2 (adopt_combined Bare.checkMerge61) (goodRegion59 hp) (goodRegion60 hp)

theorem goodRegion62 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt62) :=
  join_tree 3 (adopt_combined Bare.checkMerge62) (goodRegion54 hp) (goodRegion61 hp)

theorem goodRegion63 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt63) :=
  join_tree 4 (adopt_combined Bare.checkMerge63) (goodRegion53 hp) (goodRegion62 hp)

theorem goodRegion64 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt64) :=
  join_tree 2 (adopt_combined Bare.checkMerge64) (goodRegion52 hp) (goodRegion63 hp)

theorem goodRegion65 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt65) :=
  adopt_good hp Bare.checkRegion65

theorem goodRegion66 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt66) :=
  adopt_good hp Bare.checkRegion66

theorem goodRegion67 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt67) :=
  adopt_good hp Bare.checkRegion67

theorem goodRegion68 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt68) :=
  join_tree 3 (adopt_combined Bare.checkMerge68) (goodRegion66 hp) (goodRegion67 hp)

theorem goodRegion69 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt69) :=
  adopt_good hp Bare.checkRegion69

theorem goodRegion70 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt70) :=
  join_tree 4 (adopt_combined Bare.checkMerge70) (goodRegion68 hp) (goodRegion69 hp)

theorem goodRegion71 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt71) :=
  join_tree 2 (adopt_combined Bare.checkMerge71) (goodRegion65 hp) (goodRegion70 hp)

theorem goodRegion72 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt72) :=
  adopt_good hp Bare.checkRegion72

theorem goodRegion73 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt73) :=
  join_tree 3 (adopt_combined Bare.checkMerge73) (goodRegion71 hp) (goodRegion72 hp)

theorem goodRegion74 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt74) :=
  adopt_good hp Bare.checkRegion74

theorem goodRegion75 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt75) :=
  join_tree 4 (adopt_combined Bare.checkMerge75) (goodRegion73 hp) (goodRegion74 hp)

theorem goodRegion76 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt76) :=
  adopt_good hp Bare.checkRegion76

theorem goodRegion77 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt77) :=
  adopt_good hp Bare.checkRegion77

theorem goodRegion78 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt78) :=
  adopt_good hp Bare.checkRegion78

theorem goodRegion79 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt79) :=
  join_tree 3 (adopt_combined Bare.checkMerge79) (goodRegion77 hp) (goodRegion78 hp)

theorem goodRegion80 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt80) :=
  adopt_good hp Bare.checkRegion80

theorem goodRegion81 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt81) :=
  join_tree 1 (adopt_combined Bare.checkMerge81) (goodRegion79 hp) (goodRegion80 hp)

theorem goodRegion82 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt82) :=
  adopt_good hp Bare.checkRegion82

theorem goodRegion83 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt83) :=
  join_tree 2 (adopt_combined Bare.checkMerge83) (goodRegion81 hp) (goodRegion82 hp)

theorem goodRegion84 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt84) :=
  adopt_good hp Bare.checkRegion84

theorem goodRegion85 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt85) :=
  adopt_good hp Bare.checkRegion85

theorem goodRegion86 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt86) :=
  adopt_good hp Bare.checkRegion86

theorem goodRegion87 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt87) :=
  adopt_good hp Bare.checkRegion87

theorem goodRegion88 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt88) :=
  join_tree 1 (adopt_combined Bare.checkMerge88) (goodRegion86 hp) (goodRegion87 hp)

theorem goodRegion89 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt89) :=
  join_tree 2 (adopt_combined Bare.checkMerge89) (goodRegion85 hp) (goodRegion88 hp)

theorem goodRegion90 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt90) :=
  join_tree 4 (adopt_combined Bare.checkMerge90) (goodRegion84 hp) (goodRegion89 hp)

theorem goodRegion91 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt91) :=
  adopt_good hp Bare.checkRegion91

theorem goodRegion92 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt92) :=
  join_tree 3 (adopt_combined Bare.checkMerge92) (goodRegion90 hp) (goodRegion91 hp)

theorem goodRegion93 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt93) :=
  adopt_good hp Bare.checkRegion93

theorem goodRegion94 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt94) :=
  adopt_good hp Bare.checkRegion94

theorem goodRegion95 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt95) :=
  join_tree 3 (adopt_combined Bare.checkMerge95) (goodRegion93 hp) (goodRegion94 hp)

theorem goodRegion96 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt96) :=
  join_tree 1 (adopt_combined Bare.checkMerge96) (goodRegion92 hp) (goodRegion95 hp)

theorem goodRegion97 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt97) :=
  adopt_good hp Bare.checkRegion97

theorem goodRegion98 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt98) :=
  adopt_good hp Bare.checkRegion98

theorem goodRegion99 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt99) :=
  join_tree 3 (adopt_combined Bare.checkMerge99) (goodRegion97 hp) (goodRegion98 hp)

theorem goodRegion100 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt100) :=
  adopt_good hp Bare.checkRegion100

theorem goodRegion101 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt101) :=
  join_tree 2 (adopt_combined Bare.checkMerge101) (goodRegion99 hp) (goodRegion100 hp)

theorem goodRegion102 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt102) :=
  adopt_good hp Bare.checkRegion102

theorem goodRegion103 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt103) :=
  adopt_good hp Bare.checkRegion103

theorem goodRegion104 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt104) :=
  join_tree 2 (adopt_combined Bare.checkMerge104) (goodRegion102 hp) (goodRegion103 hp)

theorem goodRegion105 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt105) :=
  join_tree 1 (adopt_combined Bare.checkMerge105) (goodRegion101 hp) (goodRegion104 hp)

theorem goodRegion106 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt106) :=
  join_tree 2 (adopt_combined Bare.checkMerge106) (goodRegion96 hp) (goodRegion105 hp)

theorem goodRegion107 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt107) :=
  join_tree 3 (adopt_combined Bare.checkMerge107) (goodRegion83 hp) (goodRegion106 hp)

theorem goodRegion108 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt108) :=
  adopt_good hp Bare.checkRegion108

theorem goodRegion109 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt109) :=
  adopt_good hp Bare.checkRegion109

theorem goodRegion110 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt110) :=
  join_tree 3 (adopt_combined Bare.checkMerge110) (goodRegion108 hp) (goodRegion109 hp)

theorem goodRegion111 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt111) :=
  adopt_good hp Bare.checkRegion111

theorem goodRegion112 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt112) :=
  join_tree 1 (adopt_combined Bare.checkMerge112) (goodRegion110 hp) (goodRegion111 hp)

theorem goodRegion113 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt113) :=
  adopt_good hp Bare.checkRegion113

theorem goodRegion114 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt114) :=
  adopt_good hp Bare.checkRegion114

theorem goodRegion115 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt115) :=
  join_tree 1 (adopt_combined Bare.checkMerge115) (goodRegion113 hp) (goodRegion114 hp)

theorem goodRegion116 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt116) :=
  join_tree 2 (adopt_combined Bare.checkMerge116) (goodRegion112 hp) (goodRegion115 hp)

theorem goodRegion117 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt117) :=
  adopt_good hp Bare.checkRegion117

theorem goodRegion118 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt118) :=
  adopt_good hp Bare.checkRegion118

theorem goodRegion119 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt119) :=
  adopt_good hp Bare.checkRegion119

theorem goodRegion120 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt120) :=
  join_tree 1 (adopt_combined Bare.checkMerge120) (goodRegion118 hp) (goodRegion119 hp)

theorem goodRegion121 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt121) :=
  join_tree 2 (adopt_combined Bare.checkMerge121) (goodRegion117 hp) (goodRegion120 hp)

theorem goodRegion122 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt122) :=
  adopt_good hp Bare.checkRegion122

theorem goodRegion123 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt123) :=
  join_tree 4 (adopt_combined Bare.checkMerge123) (goodRegion121 hp) (goodRegion122 hp)

theorem goodRegion124 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt124) :=
  adopt_good hp Bare.checkRegion124

theorem goodRegion125 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt125) :=
  join_tree 3 (adopt_combined Bare.checkMerge125) (goodRegion123 hp) (goodRegion124 hp)

theorem goodRegion126 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt126) :=
  adopt_good hp Bare.checkRegion126

theorem goodRegion127 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt127) :=
  adopt_good hp Bare.checkRegion127

theorem goodRegion128 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt128) :=
  join_tree 3 (adopt_combined Bare.checkMerge128) (goodRegion126 hp) (goodRegion127 hp)

theorem goodRegion129 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt129) :=
  join_tree 1 (adopt_combined Bare.checkMerge129) (goodRegion125 hp) (goodRegion128 hp)

theorem goodRegion130 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt130) :=
  adopt_good hp Bare.checkRegion130

theorem goodRegion131 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt131) :=
  adopt_good hp Bare.checkRegion131

theorem goodRegion132 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt132) :=
  join_tree 3 (adopt_combined Bare.checkMerge132) (goodRegion130 hp) (goodRegion131 hp)

theorem goodRegion133 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt133) :=
  adopt_good hp Bare.checkRegion133

theorem goodRegion134 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt134) :=
  join_tree 2 (adopt_combined Bare.checkMerge134) (goodRegion132 hp) (goodRegion133 hp)

theorem goodRegion135 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt135) :=
  adopt_good hp Bare.checkRegion135

theorem goodRegion136 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt136) :=
  adopt_good hp Bare.checkRegion136

theorem goodRegion137 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt137) :=
  adopt_good hp Bare.checkRegion137

theorem goodRegion138 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt138) :=
  join_tree 4 (adopt_combined Bare.checkMerge138) (goodRegion136 hp) (goodRegion137 hp)

theorem goodRegion139 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt139) :=
  join_tree 3 (adopt_combined Bare.checkMerge139) (goodRegion135 hp) (goodRegion138 hp)

theorem goodRegion140 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt140) :=
  adopt_good hp Bare.checkRegion140

theorem goodRegion141 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt141) :=
  join_tree 2 (adopt_combined Bare.checkMerge141) (goodRegion139 hp) (goodRegion140 hp)

theorem goodRegion142 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt142) :=
  join_tree 1 (adopt_combined Bare.checkMerge142) (goodRegion134 hp) (goodRegion141 hp)

theorem goodRegion143 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt143) :=
  join_tree 2 (adopt_combined Bare.checkMerge143) (goodRegion129 hp) (goodRegion142 hp)

theorem goodRegion144 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt144) :=
  join_tree 3 (adopt_combined Bare.checkMerge144) (goodRegion116 hp) (goodRegion143 hp)

theorem goodRegion145 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt145) :=
  join_tree 4 (adopt_combined Bare.checkMerge145) (goodRegion107 hp) (goodRegion144 hp)

theorem goodRegion146 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt146) :=
  adopt_good hp Bare.checkRegion146

theorem goodRegion147 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt147) :=
  adopt_good hp Bare.checkRegion147

theorem goodRegion148 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt148) :=
  adopt_good hp Bare.checkRegion148

theorem goodRegion149 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt149) :=
  adopt_good hp Bare.checkRegion149

theorem goodRegion150 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt150) :=
  join_tree 2 (adopt_combined Bare.checkMerge150) (goodRegion148 hp) (goodRegion149 hp)

theorem goodRegion151 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt151) :=
  join_tree 3 (adopt_combined Bare.checkMerge151) (goodRegion147 hp) (goodRegion150 hp)

theorem goodRegion152 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt152) :=
  join_tree 4 (adopt_combined Bare.checkMerge152) (goodRegion146 hp) (goodRegion151 hp)

theorem goodRegion153 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt153) :=
  join_tree 2 (adopt_combined Bare.checkMerge153) (goodRegion145 hp) (goodRegion152 hp)

theorem goodRegion154 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt154) :=
  adopt_good hp Bare.checkRegion154

theorem goodRegion155 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt155) :=
  adopt_good hp Bare.checkRegion155

theorem goodRegion156 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt156) :=
  join_tree 1 (adopt_combined Bare.checkMerge156) (goodRegion154 hp) (goodRegion155 hp)

theorem goodRegion157 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt157) :=
  adopt_good hp Bare.checkRegion157

theorem goodRegion158 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt158) :=
  adopt_good hp Bare.checkRegion158

theorem goodRegion159 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt159) :=
  join_tree 3 (adopt_combined Bare.checkMerge159) (goodRegion157 hp) (goodRegion158 hp)

theorem goodRegion160 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt160) :=
  adopt_good hp Bare.checkRegion160

theorem goodRegion161 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt161) :=
  join_tree 2 (adopt_combined Bare.checkMerge161) (goodRegion159 hp) (goodRegion160 hp)

theorem goodRegion162 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt162) :=
  adopt_good hp Bare.checkRegion162

theorem goodRegion163 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt163) :=
  adopt_good hp Bare.checkRegion163

theorem goodRegion164 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt164) :=
  adopt_good hp Bare.checkRegion164

theorem goodRegion165 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt165) :=
  adopt_good hp Bare.checkRegion165

theorem goodRegion166 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt166) :=
  join_tree 2 (adopt_combined Bare.checkMerge166) (goodRegion164 hp) (goodRegion165 hp)

theorem goodRegion167 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt167) :=
  join_tree 1 (adopt_combined Bare.checkMerge167) (goodRegion163 hp) (goodRegion166 hp)

theorem goodRegion168 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt168) :=
  join_tree 4 (adopt_combined Bare.checkMerge168) (goodRegion162 hp) (goodRegion167 hp)

theorem goodRegion169 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt169) :=
  adopt_good hp Bare.checkRegion169

theorem goodRegion170 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt170) :=
  adopt_good hp Bare.checkRegion170

theorem goodRegion171 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt171) :=
  adopt_good hp Bare.checkRegion171

theorem goodRegion172 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt172) :=
  adopt_good hp Bare.checkRegion172

theorem goodRegion173 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt173) :=
  join_tree 2 (adopt_combined Bare.checkMerge173) (goodRegion171 hp) (goodRegion172 hp)

theorem goodRegion174 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt174) :=
  join_tree 1 (adopt_combined Bare.checkMerge174) (goodRegion170 hp) (goodRegion173 hp)

theorem goodRegion175 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt175) :=
  join_tree 4 (adopt_combined Bare.checkMerge175) (goodRegion169 hp) (goodRegion174 hp)

theorem goodRegion176 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt176) :=
  join_tree 3 (adopt_combined Bare.checkMerge176) (goodRegion168 hp) (goodRegion175 hp)

theorem goodRegion177 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt177) :=
  adopt_good hp Bare.checkRegion177

theorem goodRegion178 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt178) :=
  adopt_good hp Bare.checkRegion178

theorem goodRegion179 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt179) :=
  join_tree 3 (adopt_combined Bare.checkMerge179) (goodRegion177 hp) (goodRegion178 hp)

theorem goodRegion180 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt180) :=
  join_tree 2 (adopt_combined Bare.checkMerge180) (goodRegion176 hp) (goodRegion179 hp)

theorem goodRegion181 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt181) :=
  join_tree 1 (adopt_combined Bare.checkMerge181) (goodRegion161 hp) (goodRegion180 hp)

theorem goodRegion182 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt182) :=
  join_tree 2 (adopt_combined Bare.checkMerge182) (goodRegion156 hp) (goodRegion181 hp)

theorem goodRegion183 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt183) :=
  adopt_good hp Bare.checkRegion183

theorem goodRegion184 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt184) :=
  adopt_good hp Bare.checkRegion184

theorem goodRegion185 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt185) :=
  adopt_good hp Bare.checkRegion185

theorem goodRegion186 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt186) :=
  adopt_good hp Bare.checkRegion186

theorem goodRegion187 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt187) :=
  adopt_good hp Bare.checkRegion187

theorem goodRegion188 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt188) :=
  adopt_good hp Bare.checkRegion188

theorem goodRegion189 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt189) :=
  join_tree 3 (adopt_combined Bare.checkMerge189) (goodRegion187 hp) (goodRegion188 hp)

theorem goodRegion190 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt190) :=
  join_tree 4 (adopt_combined Bare.checkMerge190) (goodRegion186 hp) (goodRegion189 hp)

theorem goodRegion191 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt191) :=
  join_tree 2 (adopt_combined Bare.checkMerge191) (goodRegion185 hp) (goodRegion190 hp)

theorem goodRegion192 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt192) :=
  join_tree 1 (adopt_combined Bare.checkMerge192) (goodRegion184 hp) (goodRegion191 hp)

theorem goodRegion193 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt193) :=
  join_tree 2 (adopt_combined Bare.checkMerge193) (goodRegion183 hp) (goodRegion192 hp)

theorem goodRegion194 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt194) :=
  join_tree 3 (adopt_combined Bare.checkMerge194) (goodRegion182 hp) (goodRegion193 hp)

theorem goodRegion195 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt195) :=
  adopt_good hp Bare.checkRegion195

theorem goodRegion196 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt196) :=
  adopt_good hp Bare.checkRegion196

theorem goodRegion197 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt197) :=
  adopt_good hp Bare.checkRegion197

theorem goodRegion198 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt198) :=
  join_tree 3 (adopt_combined Bare.checkMerge198) (goodRegion196 hp) (goodRegion197 hp)

theorem goodRegion199 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt199) :=
  adopt_good hp Bare.checkRegion199

theorem goodRegion200 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt200) :=
  join_tree 2 (adopt_combined Bare.checkMerge200) (goodRegion198 hp) (goodRegion199 hp)

theorem goodRegion201 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt201) :=
  adopt_good hp Bare.checkRegion201

theorem goodRegion202 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt202) :=
  adopt_good hp Bare.checkRegion202

theorem goodRegion203 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt203) :=
  adopt_good hp Bare.checkRegion203

theorem goodRegion204 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt204) :=
  join_tree 2 (adopt_combined Bare.checkMerge204) (goodRegion202 hp) (goodRegion203 hp)

theorem goodRegion205 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt205) :=
  join_tree 1 (adopt_combined Bare.checkMerge205) (goodRegion201 hp) (goodRegion204 hp)

theorem goodRegion206 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt206) :=
  adopt_good hp Bare.checkRegion206

theorem goodRegion207 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt207) :=
  join_tree 4 (adopt_combined Bare.checkMerge207) (goodRegion205 hp) (goodRegion206 hp)

theorem goodRegion208 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt208) :=
  adopt_good hp Bare.checkRegion208

theorem goodRegion209 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt209) :=
  join_tree 3 (adopt_combined Bare.checkMerge209) (goodRegion207 hp) (goodRegion208 hp)

theorem goodRegion210 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt210) :=
  adopt_good hp Bare.checkRegion210

theorem goodRegion211 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt211) :=
  adopt_good hp Bare.checkRegion211

theorem goodRegion212 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt212) :=
  join_tree 3 (adopt_combined Bare.checkMerge212) (goodRegion210 hp) (goodRegion211 hp)

theorem goodRegion213 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt213) :=
  join_tree 2 (adopt_combined Bare.checkMerge213) (goodRegion209 hp) (goodRegion212 hp)

theorem goodRegion214 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt214) :=
  join_tree 1 (adopt_combined Bare.checkMerge214) (goodRegion200 hp) (goodRegion213 hp)

theorem goodRegion215 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt215) :=
  join_tree 2 (adopt_combined Bare.checkMerge215) (goodRegion195 hp) (goodRegion214 hp)

theorem goodRegion216 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt216) :=
  adopt_good hp Bare.checkRegion216

theorem goodRegion217 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt217) :=
  adopt_good hp Bare.checkRegion217

theorem goodRegion218 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt218) :=
  adopt_good hp Bare.checkRegion218

theorem goodRegion219 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt219) :=
  adopt_good hp Bare.checkRegion219

theorem goodRegion220 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt220) :=
  join_tree 2 (adopt_combined Bare.checkMerge220) (goodRegion218 hp) (goodRegion219 hp)

theorem goodRegion221 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt221) :=
  join_tree 1 (adopt_combined Bare.checkMerge221) (goodRegion217 hp) (goodRegion220 hp)

theorem goodRegion222 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt222) :=
  join_tree 2 (adopt_combined Bare.checkMerge222) (goodRegion216 hp) (goodRegion221 hp)

theorem goodRegion223 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt223) :=
  join_tree 3 (adopt_combined Bare.checkMerge223) (goodRegion215 hp) (goodRegion222 hp)

theorem goodRegion224 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt224) :=
  join_tree 4 (adopt_combined Bare.checkMerge224) (goodRegion194 hp) (goodRegion223 hp)

theorem goodRegion225 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt225) :=
  adopt_good hp Bare.checkRegion225

theorem goodRegion226 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt226) :=
  adopt_good hp Bare.checkRegion226

theorem goodRegion227 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt227) :=
  join_tree 1 (adopt_combined Bare.checkMerge227) (goodRegion225 hp) (goodRegion226 hp)

theorem goodRegion228 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt228) :=
  adopt_good hp Bare.checkRegion228

theorem goodRegion229 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt229) :=
  join_tree 2 (adopt_combined Bare.checkMerge229) (goodRegion227 hp) (goodRegion228 hp)

theorem goodRegion230 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt230) :=
  adopt_good hp Bare.checkRegion230

theorem goodRegion231 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt231) :=
  adopt_good hp Bare.checkRegion231

theorem goodRegion232 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt232) :=
  join_tree 1 (adopt_combined Bare.checkMerge232) (goodRegion230 hp) (goodRegion231 hp)

theorem goodRegion233 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt233) :=
  adopt_good hp Bare.checkRegion233

theorem goodRegion234 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt234) :=
  join_tree 2 (adopt_combined Bare.checkMerge234) (goodRegion232 hp) (goodRegion233 hp)

theorem goodRegion235 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt235) :=
  join_tree 3 (adopt_combined Bare.checkMerge235) (goodRegion229 hp) (goodRegion234 hp)

theorem goodRegion236 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt236) :=
  adopt_good hp Bare.checkRegion236

theorem goodRegion237 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt237) :=
  adopt_good hp Bare.checkRegion237

theorem goodRegion238 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt238) :=
  join_tree 1 (adopt_combined Bare.checkMerge238) (goodRegion236 hp) (goodRegion237 hp)

theorem goodRegion239 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt239) :=
  adopt_good hp Bare.checkRegion239

theorem goodRegion240 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt240) :=
  join_tree 2 (adopt_combined Bare.checkMerge240) (goodRegion238 hp) (goodRegion239 hp)

theorem goodRegion241 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt241) :=
  adopt_good hp Bare.checkRegion241

theorem goodRegion242 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt242) :=
  adopt_good hp Bare.checkRegion242

theorem goodRegion243 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt243) :=
  join_tree 2 (adopt_combined Bare.checkMerge243) (goodRegion241 hp) (goodRegion242 hp)

theorem goodRegion244 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt244) :=
  join_tree 3 (adopt_combined Bare.checkMerge244) (goodRegion240 hp) (goodRegion243 hp)

theorem goodRegion245 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt245) :=
  join_tree 4 (adopt_combined Bare.checkMerge245) (goodRegion235 hp) (goodRegion244 hp)

theorem goodRegion246 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt246) :=
  join_tree 2 (adopt_combined Bare.checkMerge246) (goodRegion224 hp) (goodRegion245 hp)

theorem goodRegion247 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt247) :=
  join_tree 3 (adopt_combined Bare.checkMerge247) (goodRegion153 hp) (goodRegion246 hp)

theorem goodRegion248 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt248) :=
  join_tree 4 (adopt_combined Bare.checkMerge248) (goodRegion76 hp) (goodRegion247 hp)

theorem goodRegion249 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt249) :=
  join_tree 2 (adopt_combined Bare.checkMerge249) (goodRegion75 hp) (goodRegion248 hp)

theorem goodRegion250 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt250) :=
  join_tree 3 (adopt_combined Bare.checkMerge250) (goodRegion64 hp) (goodRegion249 hp)

theorem goodRegion251 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt251) :=
  adopt_good hp Bare.checkRegion251

theorem goodRegion252 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt252) :=
  adopt_good hp Bare.checkRegion252

theorem goodRegion253 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt253) :=
  adopt_good hp Bare.checkRegion253

theorem goodRegion254 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt254) :=
  adopt_good hp Bare.checkRegion254

theorem goodRegion255 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt255) :=
  join_tree 3 (adopt_combined Bare.checkMerge255) (goodRegion253 hp) (goodRegion254 hp)

theorem goodRegion256 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt256) :=
  adopt_good hp Bare.checkRegion256

theorem goodRegion257 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt257) :=
  join_tree 4 (adopt_combined Bare.checkMerge257) (goodRegion255 hp) (goodRegion256 hp)

theorem goodRegion258 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt258) :=
  adopt_good hp Bare.checkRegion258

theorem goodRegion259 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt259) :=
  join_tree 2 (adopt_combined Bare.checkMerge259) (goodRegion257 hp) (goodRegion258 hp)

theorem goodRegion260 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt260) :=
  join_tree 3 (adopt_combined Bare.checkMerge260) (goodRegion252 hp) (goodRegion259 hp)

theorem goodRegion261 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt261) :=
  adopt_good hp Bare.checkRegion261

theorem goodRegion262 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt262) :=
  join_tree 4 (adopt_combined Bare.checkMerge262) (goodRegion260 hp) (goodRegion261 hp)

theorem goodRegion263 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt263) :=
  join_tree 2 (adopt_combined Bare.checkMerge263) (goodRegion251 hp) (goodRegion262 hp)

theorem goodRegion264 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt264) :=
  adopt_good hp Bare.checkRegion264

theorem goodRegion265 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt265) :=
  adopt_good hp Bare.checkRegion265

theorem goodRegion266 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt266) :=
  adopt_good hp Bare.checkRegion266

theorem goodRegion267 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt267) :=
  adopt_good hp Bare.checkRegion267

theorem goodRegion268 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt268) :=
  join_tree 2 (adopt_combined Bare.checkMerge268) (goodRegion266 hp) (goodRegion267 hp)

theorem goodRegion269 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt269) :=
  adopt_good hp Bare.checkRegion269

theorem goodRegion270 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt270) :=
  join_tree 1 (adopt_combined Bare.checkMerge270) (goodRegion268 hp) (goodRegion269 hp)

theorem goodRegion271 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt271) :=
  join_tree 2 (adopt_combined Bare.checkMerge271) (goodRegion265 hp) (goodRegion270 hp)

theorem goodRegion272 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt272) :=
  adopt_good hp Bare.checkRegion272

theorem goodRegion273 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt273) :=
  adopt_good hp Bare.checkRegion273

theorem goodRegion274 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt274) :=
  adopt_good hp Bare.checkRegion274

theorem goodRegion275 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt275) :=
  join_tree 1 (adopt_combined Bare.checkMerge275) (goodRegion273 hp) (goodRegion274 hp)

theorem goodRegion276 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt276) :=
  join_tree 2 (adopt_combined Bare.checkMerge276) (goodRegion272 hp) (goodRegion275 hp)

theorem goodRegion277 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt277) :=
  join_tree 3 (adopt_combined Bare.checkMerge277) (goodRegion271 hp) (goodRegion276 hp)

theorem goodRegion278 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt278) :=
  adopt_good hp Bare.checkRegion278

theorem goodRegion279 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt279) :=
  join_tree 4 (adopt_combined Bare.checkMerge279) (goodRegion277 hp) (goodRegion278 hp)

theorem goodRegion280 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt280) :=
  adopt_good hp Bare.checkRegion280

theorem goodRegion281 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt281) :=
  adopt_good hp Bare.checkRegion281

theorem goodRegion282 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt282) :=
  adopt_good hp Bare.checkRegion282

theorem goodRegion283 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt283) :=
  join_tree 1 (adopt_combined Bare.checkMerge283) (goodRegion281 hp) (goodRegion282 hp)

theorem goodRegion284 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt284) :=
  adopt_good hp Bare.checkRegion284

theorem goodRegion285 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt285) :=
  join_tree 2 (adopt_combined Bare.checkMerge285) (goodRegion283 hp) (goodRegion284 hp)

theorem goodRegion286 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt286) :=
  join_tree 3 (adopt_combined Bare.checkMerge286) (goodRegion280 hp) (goodRegion285 hp)

theorem goodRegion287 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt287) :=
  adopt_good hp Bare.checkRegion287

theorem goodRegion288 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt288) :=
  join_tree 4 (adopt_combined Bare.checkMerge288) (goodRegion286 hp) (goodRegion287 hp)

theorem goodRegion289 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt289) :=
  join_tree 2 (adopt_combined Bare.checkMerge289) (goodRegion279 hp) (goodRegion288 hp)

theorem goodRegion290 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt290) :=
  adopt_good hp Bare.checkRegion290

theorem goodRegion291 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt291) :=
  adopt_good hp Bare.checkRegion291

theorem goodRegion292 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt292) :=
  adopt_good hp Bare.checkRegion292

theorem goodRegion293 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt293) :=
  join_tree 1 (adopt_combined Bare.checkMerge293) (goodRegion291 hp) (goodRegion292 hp)

theorem goodRegion294 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt294) :=
  adopt_good hp Bare.checkRegion294

theorem goodRegion295 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt295) :=
  join_tree 2 (adopt_combined Bare.checkMerge295) (goodRegion293 hp) (goodRegion294 hp)

theorem goodRegion296 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt296) :=
  adopt_good hp Bare.checkRegion296

theorem goodRegion297 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt297) :=
  join_tree 3 (adopt_combined Bare.checkMerge297) (goodRegion295 hp) (goodRegion296 hp)

theorem goodRegion298 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt298) :=
  adopt_good hp Bare.checkRegion298

theorem goodRegion299 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt299) :=
  join_tree 4 (adopt_combined Bare.checkMerge299) (goodRegion297 hp) (goodRegion298 hp)

theorem goodRegion300 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt300) :=
  join_tree 2 (adopt_combined Bare.checkMerge300) (goodRegion290 hp) (goodRegion299 hp)

theorem goodRegion301 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt301) :=
  join_tree 3 (adopt_combined Bare.checkMerge301) (goodRegion289 hp) (goodRegion300 hp)

theorem goodRegion302 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt302) :=
  adopt_good hp Bare.checkRegion302

theorem goodRegion303 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt303) :=
  join_tree 4 (adopt_combined Bare.checkMerge303) (goodRegion301 hp) (goodRegion302 hp)

theorem goodRegion304 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt304) :=
  join_tree 2 (adopt_combined Bare.checkMerge304) (goodRegion264 hp) (goodRegion303 hp)

theorem goodRegion305 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt305) :=
  join_tree 3 (adopt_combined Bare.checkMerge305) (goodRegion263 hp) (goodRegion304 hp)

theorem goodRegion306 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt306) :=
  join_tree 4 (adopt_combined Bare.checkMerge306) (goodRegion250 hp) (goodRegion305 hp)

theorem goodRegion307 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt307) :=
  adopt_good hp Bare.checkRegion307

theorem goodRegion308 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt308) :=
  adopt_good hp Bare.checkRegion308

theorem goodRegion309 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt309) :=
  adopt_good hp Bare.checkRegion309

theorem goodRegion310 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt310) :=
  adopt_good hp Bare.checkRegion310

theorem goodRegion311 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt311) :=
  adopt_good hp Bare.checkRegion311

theorem goodRegion312 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt312) :=
  join_tree 3 (adopt_combined Bare.checkMerge312) (goodRegion310 hp) (goodRegion311 hp)

theorem goodRegion313 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt313) :=
  adopt_good hp Bare.checkRegion313

theorem goodRegion314 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt314) :=
  join_tree 4 (adopt_combined Bare.checkMerge314) (goodRegion312 hp) (goodRegion313 hp)

theorem goodRegion315 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt315) :=
  join_tree 2 (adopt_combined Bare.checkMerge315) (goodRegion309 hp) (goodRegion314 hp)

theorem goodRegion316 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt316) :=
  adopt_good hp Bare.checkRegion316

theorem goodRegion317 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt317) :=
  join_tree 3 (adopt_combined Bare.checkMerge317) (goodRegion315 hp) (goodRegion316 hp)

theorem goodRegion318 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt318) :=
  join_tree 4 (adopt_combined Bare.checkMerge318) (goodRegion308 hp) (goodRegion317 hp)

theorem goodRegion319 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt319) :=
  join_tree 2 (adopt_combined Bare.checkMerge319) (goodRegion307 hp) (goodRegion318 hp)

theorem goodRegion320 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt320) :=
  adopt_good hp Bare.checkRegion320

theorem goodRegion321 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt321) :=
  adopt_good hp Bare.checkRegion321

theorem goodRegion322 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt322) :=
  adopt_good hp Bare.checkRegion322

theorem goodRegion323 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt323) :=
  adopt_good hp Bare.checkRegion323

theorem goodRegion324 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt324) :=
  adopt_good hp Bare.checkRegion324

theorem goodRegion325 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt325) :=
  adopt_good hp Bare.checkRegion325

theorem goodRegion326 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt326) :=
  join_tree 1 (adopt_combined Bare.checkMerge326) (goodRegion324 hp) (goodRegion325 hp)

theorem goodRegion327 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt327) :=
  join_tree 2 (adopt_combined Bare.checkMerge327) (goodRegion323 hp) (goodRegion326 hp)

theorem goodRegion328 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt328) :=
  join_tree 3 (adopt_combined Bare.checkMerge328) (goodRegion322 hp) (goodRegion327 hp)

theorem goodRegion329 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt329) :=
  adopt_good hp Bare.checkRegion329

theorem goodRegion330 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt330) :=
  join_tree 4 (adopt_combined Bare.checkMerge330) (goodRegion328 hp) (goodRegion329 hp)

theorem goodRegion331 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt331) :=
  join_tree 2 (adopt_combined Bare.checkMerge331) (goodRegion321 hp) (goodRegion330 hp)

theorem goodRegion332 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt332) :=
  adopt_good hp Bare.checkRegion332

theorem goodRegion333 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt333) :=
  join_tree 3 (adopt_combined Bare.checkMerge333) (goodRegion331 hp) (goodRegion332 hp)

theorem goodRegion334 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt334) :=
  adopt_good hp Bare.checkRegion334

theorem goodRegion335 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt335) :=
  join_tree 4 (adopt_combined Bare.checkMerge335) (goodRegion333 hp) (goodRegion334 hp)

theorem goodRegion336 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt336) :=
  join_tree 2 (adopt_combined Bare.checkMerge336) (goodRegion320 hp) (goodRegion335 hp)

theorem goodRegion337 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt337) :=
  join_tree 3 (adopt_combined Bare.checkMerge337) (goodRegion319 hp) (goodRegion336 hp)

theorem goodRegion338 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt338) :=
  adopt_good hp Bare.checkRegion338

theorem goodRegion339 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt339) :=
  join_tree 4 (adopt_combined Bare.checkMerge339) (goodRegion337 hp) (goodRegion338 hp)

theorem goodRegion340 (hp : p.σ=5) : Settled p (liftTile Bare.regionAt340) :=
  join_tree 3 (adopt_combined Bare.checkMerge340) (goodRegion306 hp) (goodRegion339 hp)

theorem exits_checked (hp : p.σ=5) : Settled p topTile := goodRegion340 hp

theorem tables_checked (hp : p.σ=5) : RealTables p pageLine :=
  tables_of_settled hp (exits_checked hp)

end Wits.Gaussian.V14.Geo

end

-- V14GeoChecked 9dc747c24e74a5a47514bd6e60144a0b7c10de9736f5356d5fb8e04447805e8a
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
open Location Marked
variable {T : ℝ → ℝ}

theorem numerical_checked (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5) :
    Numerical p T :=
  numerical_from_tables ht hk hp (tables_checked hp)

theorem branches_certified (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hh : Chain.Envelope.Collar.Checks) :
    Count (R (p.fit T)) ∧ Side (R (p.fit T)) T ∧
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧ Side (fun x => R (p.fit T) (-x)) U :=
  branches_from_tables ht hk hp hh (tables_checked hp)

theorem regular_certified (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hh : Chain.Envelope.Collar.Checks) :
    PacketEstimate.MainAndOuter (R (p.fit T)) T ∧
      ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
        PacketEstimate.MainAndOuter (R (p.fit U)) U :=
  PacketEstimate.E12_from_tables ht hk hp hh (tables_checked hp)

end Wits.Gaussian.V14.Geo

end
end
