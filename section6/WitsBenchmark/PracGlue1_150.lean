/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PS0_M
public import WitsBenchmark.PracSlice1_150_F
public import WitsBenchmark.PracSlice1_151_F
public import WitsBenchmark.PracSlice1_152_F
public import WitsBenchmark.PracSlice1_153_F
public import WitsBenchmark.PracSlice1_154_F

@[expose] public section

namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option Elab.async false

theorem series1_150 :
    Segment basis1 124800 entry1_150 128960 cut1_2015
      4159391362288335821103246624676647970056526705210566747689641
      62342014756842657851020914606138235410908758050321213107457433866066603757634131519228065042320758183415888595283496310890127149168315988909636572932839376004120761347409742961657380867896799814852871
      62341990954025155291125700558060511726281498726488549532646486589469350269947661766285072596047475319239911229863091221295446562322993705463604691834619155699512590597750018574731239107174868769269723 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1950) (Segment.single tile1_1951)) (Segment.append (Segment.single tile1_1952) (Segment.single tile1_1953))) (Segment.append (Segment.append (Segment.single tile1_1954) (Segment.single tile1_1955)) (Segment.append (Segment.single tile1_1956) (Segment.single tile1_1957)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1958) (Segment.single tile1_1959)) (Segment.append (Segment.single tile1_1960) (Segment.single tile1_1961))) (Segment.append (Segment.append (Segment.single tile1_1962) (Segment.single tile1_1963)) (Segment.append (Segment.single tile1_1964) (Segment.single tile1_1965))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1966) (Segment.single tile1_1967)) (Segment.append (Segment.single tile1_1968) (Segment.single tile1_1969))) (Segment.append (Segment.append (Segment.single tile1_1970) (Segment.single tile1_1971)) (Segment.append (Segment.single tile1_1972) (Segment.single tile1_1973)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1974) (Segment.single tile1_1975)) (Segment.append (Segment.single tile1_1976) (Segment.single tile1_1977))) (Segment.append (Segment.append (Segment.single tile1_1978) (Segment.single tile1_1979)) (Segment.append (Segment.single tile1_1980) (Segment.single tile1_1981)))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1982) (Segment.single tile1_1983)) (Segment.append (Segment.single tile1_1984) (Segment.single tile1_1985))) (Segment.append (Segment.append (Segment.single tile1_1986) (Segment.single tile1_1987)) (Segment.append (Segment.single tile1_1988) (Segment.single tile1_1989)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_1990) (Segment.single tile1_1991)) (Segment.append (Segment.single tile1_1992) (Segment.single tile1_1993))) (Segment.append (Segment.append (Segment.single tile1_1994) (Segment.single tile1_1995)) (Segment.append (Segment.single tile1_1996) (Segment.single tile1_1997))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.single tile1_1998) (Segment.single tile1_1999)) (Segment.append (Segment.single tile1_2000) (Segment.single tile1_2001))) (Segment.append (Segment.append (Segment.single tile1_2002) (Segment.single tile1_2003)) (Segment.append (Segment.single tile1_2004) (Segment.single tile1_2005)))) (Segment.append (Segment.append (Segment.append (Segment.single tile1_2006) (Segment.single tile1_2007)) (Segment.append (Segment.single tile1_2008) (Segment.single tile1_2009))) (Segment.append (Segment.append (Segment.single tile1_2010) (Segment.single tile1_2011)) (Segment.append (Segment.single tile1_2012) (Segment.append (Segment.single tile1_2013) (Segment.single tile1_2014))))))))

end Wits.Gaussian.Reference.Rule.Block
