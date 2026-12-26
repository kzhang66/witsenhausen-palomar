/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRayP000_M

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.CP49
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem goodFrom0_0 : Range Good 0 10 := by
  intro s ha hb
  by_cases h0 : s=0
  · subst s;exact good0
  by_cases h1 : s=1
  · subst s;exact good1
  by_cases h2 : s=2
  · subst s;exact good2
  by_cases h3 : s=3
  · subst s;exact good3
  by_cases h4 : s=4
  · subst s;exact good4
  by_cases h5 : s=5
  · subst s;exact good5
  by_cases h6 : s=6
  · subst s;exact good6
  by_cases h7 : s=7
  · subst s;exact good7
  by_cases h8 : s=8
  · subst s;exact good8
  have he : s=9 := by omega
  subst s;exact good9

theorem goodFrom0_10 : Range Good 10 20 := by
  intro s ha hb
  by_cases h10 : s=10
  · subst s;exact good10
  by_cases h11 : s=11
  · subst s;exact good11
  by_cases h12 : s=12
  · subst s;exact good12
  by_cases h13 : s=13
  · subst s;exact good13
  by_cases h14 : s=14
  · subst s;exact good14
  by_cases h15 : s=15
  · subst s;exact good15
  by_cases h16 : s=16
  · subst s;exact good16
  by_cases h17 : s=17
  · subst s;exact good17
  by_cases h18 : s=18
  · subst s;exact good18
  have he : s=19 := by omega
  subst s;exact good19

theorem goodFrom0_20 : Range Good 20 30 := by
  intro s ha hb
  by_cases h20 : s=20
  · subst s;exact good20
  by_cases h21 : s=21
  · subst s;exact good21
  by_cases h22 : s=22
  · subst s;exact good22
  by_cases h23 : s=23
  · subst s;exact good23
  by_cases h24 : s=24
  · subst s;exact good24
  by_cases h25 : s=25
  · subst s;exact good25
  by_cases h26 : s=26
  · subst s;exact good26
  by_cases h27 : s=27
  · subst s;exact good27
  by_cases h28 : s=28
  · subst s;exact good28
  have he : s=29 := by omega
  subst s;exact good29

theorem goodFrom0_30 : Range Good 30 40 := by
  intro s ha hb
  by_cases h30 : s=30
  · subst s;exact good30
  by_cases h31 : s=31
  · subst s;exact good31
  by_cases h32 : s=32
  · subst s;exact good32
  by_cases h33 : s=33
  · subst s;exact good33
  by_cases h34 : s=34
  · subst s;exact good34
  by_cases h35 : s=35
  · subst s;exact good35
  by_cases h36 : s=36
  · subst s;exact good36
  by_cases h37 : s=37
  · subst s;exact good37
  by_cases h38 : s=38
  · subst s;exact good38
  have he : s=39 := by omega
  subst s;exact good39

theorem goodFrom0_40 : Range Good 40 50 := by
  intro s ha hb
  by_cases h40 : s=40
  · subst s;exact good40
  by_cases h41 : s=41
  · subst s;exact good41
  by_cases h42 : s=42
  · subst s;exact good42
  by_cases h43 : s=43
  · subst s;exact good43
  by_cases h44 : s=44
  · subst s;exact good44
  by_cases h45 : s=45
  · subst s;exact good45
  by_cases h46 : s=46
  · subst s;exact good46
  by_cases h47 : s=47
  · subst s;exact good47
  by_cases h48 : s=48
  · subst s;exact good48
  have he : s=49 := by omega
  subst s;exact good49

theorem goodFrom0_50 : Range Good 50 60 := by
  intro s ha hb
  by_cases h50 : s=50
  · subst s;exact good50
  by_cases h51 : s=51
  · subst s;exact good51
  by_cases h52 : s=52
  · subst s;exact good52
  by_cases h53 : s=53
  · subst s;exact good53
  by_cases h54 : s=54
  · subst s;exact good54
  by_cases h55 : s=55
  · subst s;exact good55
  by_cases h56 : s=56
  · subst s;exact good56
  by_cases h57 : s=57
  · subst s;exact good57
  by_cases h58 : s=58
  · subst s;exact good58
  have he : s=59 := by omega
  subst s;exact good59


theorem edges : Range Good 0 60 :=
  appendRange (appendRange goodFrom0_0 (appendRange goodFrom0_10 goodFrom0_20))
    (appendRange goodFrom0_30 (appendRange goodFrom0_40 goodFrom0_50))

theorem edge_table : ∀ t : Fin 60,
    (t.val < 40 → stop t ≤ 182) ∧
    (t.val = 5 ∨ t.val = 6 → stop t ≤ 180) ∧
    (7 ≤ t.val → t.val ≤ 15 → stop t ≤ 179) ∧
    stop t ≤ 190 := by decide +kernel

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.CP49
