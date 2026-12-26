/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_155_F
public import WitsBenchmark.PracSlice1_156_F
public import WitsBenchmark.PracSlice1_157_F
public import WitsBenchmark.PracSlice1_158_F
public import WitsBenchmark.PracSlice1_159_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_155 :
    Segment basis1 128960 entry1_155 133120 cut1_2080
      198027030750787039274950735299375753753737717666289172129
      3052506069454475669227451670025804481374458512431071511450340675092323764630405208109690719535320797426963211741764320070088809846823705978490106524044182233352060691260223037425473412204088365289
      3052435816521323699840853415535437833563131729551794530862784140446841683771274670083942019351715859052058862283430157115052396053608061041853818626548539801497204667246093131810360640201208813032 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2015) (Segment.single tile1_2016)) (Segment.append (Segment.single tile1_2017) (Segment.single tile1_2018))) (Segment.append (Segment.append (Segment.single tile1_2019) (Segment.single tile1_2020)) (Segment.append (Segment.single tile1_2021) (Segment.single tile1_2022)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2023) (Segment.single tile1_2024)) (Segment.append (Segment.single tile1_2025) (Segment.single tile1_2026))) (Segment.append (Segment.append (Segment.single tile1_2027) (Segment.single tile1_2028)) (Segment.append (Segment.single tile1_2029) (Segment.single tile1_2030))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2031) (Segment.single tile1_2032)) (Segment.append (Segment.single tile1_2033) (Segment.single tile1_2034))) (Segment.append (Segment.append (Segment.single tile1_2035) (Segment.single tile1_2036)) (Segment.append (Segment.single tile1_2037) (Segment.single tile1_2038)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2039) (Segment.single tile1_2040)) (Segment.append (Segment.single tile1_2041) (Segment.single tile1_2042))) (Segment.append (Segment.append (Segment.single tile1_2043) (Segment.single tile1_2044)) (Segment.append (Segment.single tile1_2045) (Segment.single tile1_2046)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2047) (Segment.single tile1_2048)) (Segment.append (Segment.single tile1_2049) (Segment.single tile1_2050))) (Segment.append (Segment.append (Segment.single tile1_2051) (Segment.single tile1_2052)) (Segment.append (Segment.single tile1_2053) (Segment.single tile1_2054)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2055) (Segment.single tile1_2056)) (Segment.append (Segment.single tile1_2057) (Segment.single tile1_2058))) (Segment.append (Segment.append (Segment.single tile1_2059) (Segment.single tile1_2060)) (Segment.append (Segment.single tile1_2061) (Segment.single tile1_2062))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_2063) (Segment.single tile1_2064)) (Segment.append (Segment.single tile1_2065) (Segment.single tile1_2066))) (Segment.append (Segment.append (Segment.single tile1_2067) (Segment.single tile1_2068)) (Segment.append (Segment.single tile1_2069) (Segment.single tile1_2070)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2071) (Segment.single tile1_2072)) (Segment.append (Segment.single tile1_2073) (Segment.single tile1_2074))) (Segment.append (Segment.append (Segment.single tile1_2075) (Segment.single tile1_2076)) (Segment.append (Segment.single tile1_2077) (Segment.append (Segment.single tile1_2078) (Segment.single tile1_2079))))))))

end Wits.Gaussian.Reference.Rule.Block
