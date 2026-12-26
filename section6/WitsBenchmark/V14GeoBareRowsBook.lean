/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoBareLocks3220_M
public import WitsBenchmark.V14GeoBareRows4552_F

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 14000000
set_option maxRecDepth 6500

theorem supplyCert0 (seed : Start) : certified (rowTest ringAt) rowSet0 8 := certify_block (f:=rowSet0) (u:=(rowTest ringAt)) seed

theorem supplyCert8 : certified (rowTest ringAt) rowSet8 11 := certify_block (f:=rowSet8) (u:=(rowTest ringAt)) accepted8

def supplyPart0To8 : Nat → Record := joined 8 rowSet0 rowSet8

theorem supplyPart0To8Proof (seed : Start) : certified (rowTest ringAt) supplyPart0To8 19 := certify_join (supplyCert0 seed) supplyCert8

theorem supplyCert19 : certified (rowTest ringAt) rowSet19 11 := certify_block (f:=rowSet19) (u:=(rowTest ringAt)) accepted19

theorem supplyCert30 : certified (rowTest ringAt) rowSet30 11 := certify_block (f:=rowSet30) (u:=(rowTest ringAt)) accepted30

def supplyPart19To30 : Nat → Record := joined 11 rowSet19 rowSet30

theorem supplyPart19To30Proof : certified (rowTest ringAt) supplyPart19To30 22 := certify_join supplyCert19 supplyCert30

def supplyPart0To30 : Nat → Record := joined 19 supplyPart0To8 supplyPart19To30

theorem supplyPart0To30Proof (seed : Start) : certified (rowTest ringAt) supplyPart0To30 41 := certify_join (supplyPart0To8Proof seed) supplyPart19To30Proof

theorem supplyCert41 : certified (rowTest ringAt) rowSet41 11 := certify_block (f:=rowSet41) (u:=(rowTest ringAt)) accepted41

theorem supplyCert52 : certified (rowTest ringAt) rowSet52 11 := certify_block (f:=rowSet52) (u:=(rowTest ringAt)) accepted52

def supplyPart41To52 : Nat → Record := joined 11 rowSet41 rowSet52

theorem supplyPart41To52Proof : certified (rowTest ringAt) supplyPart41To52 22 := certify_join supplyCert41 supplyCert52

theorem supplyCert63 : certified (rowTest ringAt) rowSet63 12 := certify_block (f:=rowSet63) (u:=(rowTest ringAt)) accepted63

theorem supplyCert75 : certified (rowTest ringAt) rowSet75 12 := certify_block (f:=rowSet75) (u:=(rowTest ringAt)) accepted75

def supplyPart63To75 : Nat → Record := joined 12 rowSet63 rowSet75

theorem supplyPart63To75Proof : certified (rowTest ringAt) supplyPart63To75 24 := certify_join supplyCert63 supplyCert75

def supplyPart41To75 : Nat → Record := joined 22 supplyPart41To52 supplyPart63To75

theorem supplyPart41To75Proof : certified (rowTest ringAt) supplyPart41To75 46 := certify_join supplyPart41To52Proof supplyPart63To75Proof

def supplyPart0To75 : Nat → Record := joined 41 supplyPart0To30 supplyPart41To75

theorem supplyPart0To75Proof (seed : Start) : certified (rowTest ringAt) supplyPart0To75 87 := certify_join (supplyPart0To30Proof seed) supplyPart41To75Proof

theorem supplyCert87 : certified (rowTest ringAt) rowSet87 12 := certify_block (f:=rowSet87) (u:=(rowTest ringAt)) accepted87

theorem supplyCert99 : certified (rowTest ringAt) rowSet99 12 := certify_block (f:=rowSet99) (u:=(rowTest ringAt)) accepted99

def supplyPart87To99 : Nat → Record := joined 12 rowSet87 rowSet99

theorem supplyPart87To99Proof : certified (rowTest ringAt) supplyPart87To99 24 := certify_join supplyCert87 supplyCert99

theorem supplyCert111 : certified (rowTest ringAt) rowSet111 12 := certify_block (f:=rowSet111) (u:=(rowTest ringAt)) accepted111

theorem supplyCert123 : certified (rowTest ringAt) rowSet123 12 := certify_block (f:=rowSet123) (u:=(rowTest ringAt)) accepted123

def supplyPart111To123 : Nat → Record := joined 12 rowSet111 rowSet123

theorem supplyPart111To123Proof : certified (rowTest ringAt) supplyPart111To123 24 := certify_join supplyCert111 supplyCert123

def supplyPart87To123 : Nat → Record := joined 24 supplyPart87To99 supplyPart111To123

theorem supplyPart87To123Proof : certified (rowTest ringAt) supplyPart87To123 48 := certify_join supplyPart87To99Proof supplyPart111To123Proof

theorem supplyCert135 : certified (rowTest ringAt) rowSet135 12 := certify_block (f:=rowSet135) (u:=(rowTest ringAt)) accepted135

theorem supplyCert147 : certified (rowTest ringAt) rowSet147 12 := certify_block (f:=rowSet147) (u:=(rowTest ringAt)) accepted147

def supplyPart135To147 : Nat → Record := joined 12 rowSet135 rowSet147

theorem supplyPart135To147Proof : certified (rowTest ringAt) supplyPart135To147 24 := certify_join supplyCert135 supplyCert147

theorem supplyCert159 : certified (rowTest ringAt) rowSet159 13 := certify_block (f:=rowSet159) (u:=(rowTest ringAt)) accepted159

theorem supplyCert172 : certified (rowTest ringAt) rowSet172 13 := certify_block (f:=rowSet172) (u:=(rowTest ringAt)) accepted172

theorem supplyCert185 : certified (rowTest ringAt) rowSet185 13 := certify_block (f:=rowSet185) (u:=(rowTest ringAt)) accepted185

def supplyPart172To185 : Nat → Record := joined 13 rowSet172 rowSet185

theorem supplyPart172To185Proof : certified (rowTest ringAt) supplyPart172To185 26 := certify_join supplyCert172 supplyCert185

def supplyPart159To185 : Nat → Record := joined 13 rowSet159 supplyPart172To185

theorem supplyPart159To185Proof : certified (rowTest ringAt) supplyPart159To185 39 := certify_join supplyCert159 supplyPart172To185Proof

def supplyPart135To185 : Nat → Record := joined 24 supplyPart135To147 supplyPart159To185

theorem supplyPart135To185Proof : certified (rowTest ringAt) supplyPart135To185 63 := certify_join supplyPart135To147Proof supplyPart159To185Proof

def supplyPart87To185 : Nat → Record := joined 48 supplyPart87To123 supplyPart135To185

theorem supplyPart87To185Proof : certified (rowTest ringAt) supplyPart87To185 111 := certify_join supplyPart87To123Proof supplyPart135To185Proof

def supplyPart0To185 : Nat → Record := joined 87 supplyPart0To75 supplyPart87To185

theorem supplyPart0To185Proof (seed : Start) : certified (rowTest ringAt) supplyPart0To185 198 := certify_join (supplyPart0To75Proof seed) supplyPart87To185Proof

theorem supplyCert198 : certified (rowTest ringAt) rowSet198 13 := certify_block (f:=rowSet198) (u:=(rowTest ringAt)) accepted198

theorem supplyCert211 : certified (rowTest ringAt) rowSet211 13 := certify_block (f:=rowSet211) (u:=(rowTest ringAt)) accepted211

def supplyPart198To211 : Nat → Record := joined 13 rowSet198 rowSet211

theorem supplyPart198To211Proof : certified (rowTest ringAt) supplyPart198To211 26 := certify_join supplyCert198 supplyCert211

theorem supplyCert224 : certified (rowTest ringAt) rowSet224 13 := certify_block (f:=rowSet224) (u:=(rowTest ringAt)) accepted224

theorem supplyCert237 : certified (rowTest ringAt) rowSet237 13 := certify_block (f:=rowSet237) (u:=(rowTest ringAt)) accepted237

def supplyPart224To237 : Nat → Record := joined 13 rowSet224 rowSet237

theorem supplyPart224To237Proof : certified (rowTest ringAt) supplyPart224To237 26 := certify_join supplyCert224 supplyCert237

def supplyPart198To237 : Nat → Record := joined 26 supplyPart198To211 supplyPart224To237

theorem supplyPart198To237Proof : certified (rowTest ringAt) supplyPart198To237 52 := certify_join supplyPart198To211Proof supplyPart224To237Proof

theorem supplyCert250 : certified (rowTest ringAt) rowSet250 13 := certify_block (f:=rowSet250) (u:=(rowTest ringAt)) accepted250

theorem supplyCert263 : certified (rowTest ringAt) rowSet263 13 := certify_block (f:=rowSet263) (u:=(rowTest ringAt)) accepted263

def supplyPart250To263 : Nat → Record := joined 13 rowSet250 rowSet263

theorem supplyPart250To263Proof : certified (rowTest ringAt) supplyPart250To263 26 := certify_join supplyCert250 supplyCert263

theorem supplyCert276 : certified (rowTest ringAt) rowSet276 13 := certify_block (f:=rowSet276) (u:=(rowTest ringAt)) accepted276

theorem supplyCert289 : certified (rowTest ringAt) rowSet289 14 := certify_block (f:=rowSet289) (u:=(rowTest ringAt)) accepted289

theorem supplyCert303 : certified (rowTest ringAt) rowSet303 14 := certify_block (f:=rowSet303) (u:=(rowTest ringAt)) accepted303

def supplyPart289To303 : Nat → Record := joined 14 rowSet289 rowSet303

theorem supplyPart289To303Proof : certified (rowTest ringAt) supplyPart289To303 28 := certify_join supplyCert289 supplyCert303

def supplyPart276To303 : Nat → Record := joined 13 rowSet276 supplyPart289To303

theorem supplyPart276To303Proof : certified (rowTest ringAt) supplyPart276To303 41 := certify_join supplyCert276 supplyPart289To303Proof

def supplyPart250To303 : Nat → Record := joined 26 supplyPart250To263 supplyPart276To303

theorem supplyPart250To303Proof : certified (rowTest ringAt) supplyPart250To303 67 := certify_join supplyPart250To263Proof supplyPart276To303Proof

def supplyPart198To303 : Nat → Record := joined 52 supplyPart198To237 supplyPart250To303

theorem supplyPart198To303Proof : certified (rowTest ringAt) supplyPart198To303 119 := certify_join supplyPart198To237Proof supplyPart250To303Proof

theorem supplyCert317 : certified (rowTest ringAt) rowSet317 14 := certify_block (f:=rowSet317) (u:=(rowTest ringAt)) accepted317

theorem supplyCert331 : certified (rowTest ringAt) rowSet331 14 := certify_block (f:=rowSet331) (u:=(rowTest ringAt)) accepted331

def supplyPart317To331 : Nat → Record := joined 14 rowSet317 rowSet331

theorem supplyPart317To331Proof : certified (rowTest ringAt) supplyPart317To331 28 := certify_join supplyCert317 supplyCert331

theorem supplyCert345 : certified (rowTest ringAt) rowSet345 14 := certify_block (f:=rowSet345) (u:=(rowTest ringAt)) accepted345

theorem supplyCert359 : certified (rowTest ringAt) rowSet359 14 := certify_block (f:=rowSet359) (u:=(rowTest ringAt)) accepted359

def supplyPart345To359 : Nat → Record := joined 14 rowSet345 rowSet359

theorem supplyPart345To359Proof : certified (rowTest ringAt) supplyPart345To359 28 := certify_join supplyCert345 supplyCert359

def supplyPart317To359 : Nat → Record := joined 28 supplyPart317To331 supplyPart345To359

theorem supplyPart317To359Proof : certified (rowTest ringAt) supplyPart317To359 56 := certify_join supplyPart317To331Proof supplyPart345To359Proof

theorem supplyCert373 : certified (rowTest ringAt) rowSet373 14 := certify_block (f:=rowSet373) (u:=(rowTest ringAt)) accepted373

theorem supplyCert387 : certified (rowTest ringAt) rowSet387 14 := certify_block (f:=rowSet387) (u:=(rowTest ringAt)) accepted387

def supplyPart373To387 : Nat → Record := joined 14 rowSet373 rowSet387

theorem supplyPart373To387Proof : certified (rowTest ringAt) supplyPart373To387 28 := certify_join supplyCert373 supplyCert387

theorem supplyCert401 : certified (rowTest ringAt) rowSet401 14 := certify_block (f:=rowSet401) (u:=(rowTest ringAt)) accepted401

theorem supplyCert415 : certified (rowTest ringAt) rowSet415 14 := certify_block (f:=rowSet415) (u:=(rowTest ringAt)) accepted415

theorem supplyCert429 : certified (rowTest ringAt) rowSet429 15 := certify_block (f:=rowSet429) (u:=(rowTest ringAt)) accepted429

def supplyPart415To429 : Nat → Record := joined 14 rowSet415 rowSet429

theorem supplyPart415To429Proof : certified (rowTest ringAt) supplyPart415To429 29 := certify_join supplyCert415 supplyCert429

def supplyPart401To429 : Nat → Record := joined 14 rowSet401 supplyPart415To429

theorem supplyPart401To429Proof : certified (rowTest ringAt) supplyPart401To429 43 := certify_join supplyCert401 supplyPart415To429Proof

def supplyPart373To429 : Nat → Record := joined 28 supplyPart373To387 supplyPart401To429

theorem supplyPart373To429Proof : certified (rowTest ringAt) supplyPart373To429 71 := certify_join supplyPart373To387Proof supplyPart401To429Proof

def supplyPart317To429 : Nat → Record := joined 56 supplyPart317To359 supplyPart373To429

theorem supplyPart317To429Proof : certified (rowTest ringAt) supplyPart317To429 127 := certify_join supplyPart317To359Proof supplyPart373To429Proof

def supplyPart198To429 : Nat → Record := joined 119 supplyPart198To303 supplyPart317To429

theorem supplyPart198To429Proof : certified (rowTest ringAt) supplyPart198To429 246 := certify_join supplyPart198To303Proof supplyPart317To429Proof

def supplyPart0To429 : Nat → Record := joined 198 supplyPart0To185 supplyPart198To429

theorem supplyPart0To429Proof (seed : Start) : certified (rowTest ringAt) supplyPart0To429 444 := certify_join (supplyPart0To185Proof seed) supplyPart198To429Proof

theorem supplyCert444 : certified (rowTest ringAt) rowSet444 15 := certify_block (f:=rowSet444) (u:=(rowTest ringAt)) accepted444

theorem supplyCert459 : certified (rowTest ringAt) rowSet459 15 := certify_block (f:=rowSet459) (u:=(rowTest ringAt)) accepted459

def supplyPart444To459 : Nat → Record := joined 15 rowSet444 rowSet459

theorem supplyPart444To459Proof : certified (rowTest ringAt) supplyPart444To459 30 := certify_join supplyCert444 supplyCert459

theorem supplyCert474 : certified (rowTest ringAt) rowSet474 15 := certify_block (f:=rowSet474) (u:=(rowTest ringAt)) accepted474

theorem supplyCert489 : certified (rowTest ringAt) rowSet489 15 := certify_block (f:=rowSet489) (u:=(rowTest ringAt)) accepted489

def supplyPart474To489 : Nat → Record := joined 15 rowSet474 rowSet489

theorem supplyPart474To489Proof : certified (rowTest ringAt) supplyPart474To489 30 := certify_join supplyCert474 supplyCert489

def supplyPart444To489 : Nat → Record := joined 30 supplyPart444To459 supplyPart474To489

theorem supplyPart444To489Proof : certified (rowTest ringAt) supplyPart444To489 60 := certify_join supplyPart444To459Proof supplyPart474To489Proof

theorem supplyCert504 : certified (rowTest ringAt) rowSet504 15 := certify_block (f:=rowSet504) (u:=(rowTest ringAt)) accepted504

theorem supplyCert519 : certified (rowTest ringAt) rowSet519 16 := certify_block (f:=rowSet519) (u:=(rowTest ringAt)) accepted519

def supplyPart504To519 : Nat → Record := joined 15 rowSet504 rowSet519

theorem supplyPart504To519Proof : certified (rowTest ringAt) supplyPart504To519 31 := certify_join supplyCert504 supplyCert519

theorem supplyCert535 : certified (rowTest ringAt) rowSet535 16 := certify_block (f:=rowSet535) (u:=(rowTest ringAt)) accepted535

theorem supplyCert551 : certified (rowTest ringAt) rowSet551 16 := certify_block (f:=rowSet551) (u:=(rowTest ringAt)) accepted551

theorem supplyCert567 : certified (rowTest ringAt) rowSet567 16 := certify_block (f:=rowSet567) (u:=(rowTest ringAt)) accepted567

def supplyPart551To567 : Nat → Record := joined 16 rowSet551 rowSet567

theorem supplyPart551To567Proof : certified (rowTest ringAt) supplyPart551To567 32 := certify_join supplyCert551 supplyCert567

def supplyPart535To567 : Nat → Record := joined 16 rowSet535 supplyPart551To567

theorem supplyPart535To567Proof : certified (rowTest ringAt) supplyPart535To567 48 := certify_join supplyCert535 supplyPart551To567Proof

def supplyPart504To567 : Nat → Record := joined 31 supplyPart504To519 supplyPart535To567

theorem supplyPart504To567Proof : certified (rowTest ringAt) supplyPart504To567 79 := certify_join supplyPart504To519Proof supplyPart535To567Proof

def supplyPart444To567 : Nat → Record := joined 60 supplyPart444To489 supplyPart504To567

theorem supplyPart444To567Proof : certified (rowTest ringAt) supplyPart444To567 139 := certify_join supplyPart444To489Proof supplyPart504To567Proof

theorem supplyCert583 : certified (rowTest ringAt) rowSet583 16 := certify_block (f:=rowSet583) (u:=(rowTest ringAt)) accepted583

theorem supplyCert599 : certified (rowTest ringAt) rowSet599 16 := certify_block (f:=rowSet599) (u:=(rowTest ringAt)) accepted599

def supplyPart583To599 : Nat → Record := joined 16 rowSet583 rowSet599

theorem supplyPart583To599Proof : certified (rowTest ringAt) supplyPart583To599 32 := certify_join supplyCert583 supplyCert599

theorem supplyCert615 : certified (rowTest ringAt) rowSet615 17 := certify_block (f:=rowSet615) (u:=(rowTest ringAt)) accepted615

theorem supplyCert632 : certified (rowTest ringAt) rowSet632 17 := certify_block (f:=rowSet632) (u:=(rowTest ringAt)) accepted632

def supplyPart615To632 : Nat → Record := joined 17 rowSet615 rowSet632

theorem supplyPart615To632Proof : certified (rowTest ringAt) supplyPart615To632 34 := certify_join supplyCert615 supplyCert632

def supplyPart583To632 : Nat → Record := joined 32 supplyPart583To599 supplyPart615To632

theorem supplyPart583To632Proof : certified (rowTest ringAt) supplyPart583To632 66 := certify_join supplyPart583To599Proof supplyPart615To632Proof

theorem supplyCert649 : certified (rowTest ringAt) rowSet649 17 := certify_block (f:=rowSet649) (u:=(rowTest ringAt)) accepted649

theorem supplyCert666 : certified (rowTest ringAt) rowSet666 17 := certify_block (f:=rowSet666) (u:=(rowTest ringAt)) accepted666

def supplyPart649To666 : Nat → Record := joined 17 rowSet649 rowSet666

theorem supplyPart649To666Proof : certified (rowTest ringAt) supplyPart649To666 34 := certify_join supplyCert649 supplyCert666

theorem supplyCert683 : certified (rowTest ringAt) rowSet683 18 := certify_block (f:=rowSet683) (u:=(rowTest ringAt)) accepted683

theorem supplyCert701 : certified (rowTest ringAt) rowSet701 18 := certify_block (f:=rowSet701) (u:=(rowTest ringAt)) accepted701

theorem supplyCert719 : certified (rowTest ringAt) rowSet719 18 := certify_block (f:=rowSet719) (u:=(rowTest ringAt)) accepted719

def supplyPart701To719 : Nat → Record := joined 18 rowSet701 rowSet719

theorem supplyPart701To719Proof : certified (rowTest ringAt) supplyPart701To719 36 := certify_join supplyCert701 supplyCert719

def supplyPart683To719 : Nat → Record := joined 18 rowSet683 supplyPart701To719

theorem supplyPart683To719Proof : certified (rowTest ringAt) supplyPart683To719 54 := certify_join supplyCert683 supplyPart701To719Proof

def supplyPart649To719 : Nat → Record := joined 34 supplyPart649To666 supplyPart683To719

theorem supplyPart649To719Proof : certified (rowTest ringAt) supplyPart649To719 88 := certify_join supplyPart649To666Proof supplyPart683To719Proof

def supplyPart583To719 : Nat → Record := joined 66 supplyPart583To632 supplyPart649To719

theorem supplyPart583To719Proof : certified (rowTest ringAt) supplyPart583To719 154 := certify_join supplyPart583To632Proof supplyPart649To719Proof

def supplyPart444To719 : Nat → Record := joined 139 supplyPart444To567 supplyPart583To719

theorem supplyPart444To719Proof : certified (rowTest ringAt) supplyPart444To719 293 := certify_join supplyPart444To567Proof supplyPart583To719Proof

theorem supplyCert737 : certified (rowTest ringAt) rowSet737 18 := certify_block (f:=rowSet737) (u:=(rowTest ringAt)) accepted737

theorem supplyCert755 : certified (rowTest ringAt) rowSet755 18 := certify_block (f:=rowSet755) (u:=(rowTest ringAt)) accepted755

def supplyPart737To755 : Nat → Record := joined 18 rowSet737 rowSet755

theorem supplyPart737To755Proof : certified (rowTest ringAt) supplyPart737To755 36 := certify_join supplyCert737 supplyCert755

theorem supplyCert773 : certified (rowTest ringAt) rowSet773 19 := certify_block (f:=rowSet773) (u:=(rowTest ringAt)) accepted773

theorem supplyCert792 : certified (rowTest ringAt) rowSet792 19 := certify_block (f:=rowSet792) (u:=(rowTest ringAt)) accepted792

def supplyPart773To792 : Nat → Record := joined 19 rowSet773 rowSet792

theorem supplyPart773To792Proof : certified (rowTest ringAt) supplyPart773To792 38 := certify_join supplyCert773 supplyCert792

def supplyPart737To792 : Nat → Record := joined 36 supplyPart737To755 supplyPart773To792

theorem supplyPart737To792Proof : certified (rowTest ringAt) supplyPart737To792 74 := certify_join supplyPart737To755Proof supplyPart773To792Proof

theorem supplyCert811 : certified (rowTest ringAt) rowSet811 19 := certify_block (f:=rowSet811) (u:=(rowTest ringAt)) accepted811

theorem supplyCert830 : certified (rowTest ringAt) rowSet830 20 := certify_block (f:=rowSet830) (u:=(rowTest ringAt)) accepted830

def supplyPart811To830 : Nat → Record := joined 19 rowSet811 rowSet830

theorem supplyPart811To830Proof : certified (rowTest ringAt) supplyPart811To830 39 := certify_join supplyCert811 supplyCert830

theorem supplyCert850 : certified (rowTest ringAt) rowSet850 20 := certify_block (f:=rowSet850) (u:=(rowTest ringAt)) accepted850

theorem supplyCert870 : certified (rowTest ringAt) rowSet870 20 := certify_block (f:=rowSet870) (u:=(rowTest ringAt)) accepted870

theorem supplyCert890 : certified (rowTest ringAt) rowSet890 20 := certify_block (f:=rowSet890) (u:=(rowTest ringAt)) accepted890

def supplyPart870To890 : Nat → Record := joined 20 rowSet870 rowSet890

theorem supplyPart870To890Proof : certified (rowTest ringAt) supplyPart870To890 40 := certify_join supplyCert870 supplyCert890

def supplyPart850To890 : Nat → Record := joined 20 rowSet850 supplyPart870To890

theorem supplyPart850To890Proof : certified (rowTest ringAt) supplyPart850To890 60 := certify_join supplyCert850 supplyPart870To890Proof

def supplyPart811To890 : Nat → Record := joined 39 supplyPart811To830 supplyPart850To890

theorem supplyPart811To890Proof : certified (rowTest ringAt) supplyPart811To890 99 := certify_join supplyPart811To830Proof supplyPart850To890Proof

def supplyPart737To890 : Nat → Record := joined 74 supplyPart737To792 supplyPart811To890

theorem supplyPart737To890Proof : certified (rowTest ringAt) supplyPart737To890 173 := certify_join supplyPart737To792Proof supplyPart811To890Proof

theorem supplyCert910 : certified (rowTest ringAt) rowSet910 21 := certify_block (f:=rowSet910) (u:=(rowTest ringAt)) accepted910

theorem supplyCert931 : certified (rowTest ringAt) rowSet931 21 := certify_block (f:=rowSet931) (u:=(rowTest ringAt)) accepted931

def supplyPart910To931 : Nat → Record := joined 21 rowSet910 rowSet931

theorem supplyPart910To931Proof : certified (rowTest ringAt) supplyPart910To931 42 := certify_join supplyCert910 supplyCert931

theorem supplyCert952 : certified (rowTest ringAt) rowSet952 22 := certify_block (f:=rowSet952) (u:=(rowTest ringAt)) accepted952

theorem supplyCert974 : certified (rowTest ringAt) rowSet974 22 := certify_block (f:=rowSet974) (u:=(rowTest ringAt)) accepted974

def supplyPart952To974 : Nat → Record := joined 22 rowSet952 rowSet974

theorem supplyPart952To974Proof : certified (rowTest ringAt) supplyPart952To974 44 := certify_join supplyCert952 supplyCert974

def supplyPart910To974 : Nat → Record := joined 42 supplyPart910To931 supplyPart952To974

theorem supplyPart910To974Proof : certified (rowTest ringAt) supplyPart910To974 86 := certify_join supplyPart910To931Proof supplyPart952To974Proof

theorem supplyCert996 : certified (rowTest ringAt) rowSet996 23 := certify_block (f:=rowSet996) (u:=(rowTest ringAt)) accepted996

theorem supplyCert1019 : certified (rowTest ringAt) rowSet1019 23 := certify_block (f:=rowSet1019) (u:=(rowTest ringAt)) accepted1019

def supplyPart996To1019 : Nat → Record := joined 23 rowSet996 rowSet1019

theorem supplyPart996To1019Proof : certified (rowTest ringAt) supplyPart996To1019 46 := certify_join supplyCert996 supplyCert1019

theorem supplyCert1042 : certified (rowTest ringAt) rowSet1042 23 := certify_block (f:=rowSet1042) (u:=(rowTest ringAt)) accepted1042

theorem supplyCert1065 : certified (rowTest ringAt) rowSet1065 24 := certify_block (f:=rowSet1065) (u:=(rowTest ringAt)) accepted1065

theorem supplyCert1089 : certified (rowTest ringAt) rowSet1089 24 := certify_block (f:=rowSet1089) (u:=(rowTest ringAt)) accepted1089

def supplyPart1065To1089 : Nat → Record := joined 24 rowSet1065 rowSet1089

theorem supplyPart1065To1089Proof : certified (rowTest ringAt) supplyPart1065To1089 48 := certify_join supplyCert1065 supplyCert1089

def supplyPart1042To1089 : Nat → Record := joined 23 rowSet1042 supplyPart1065To1089

theorem supplyPart1042To1089Proof : certified (rowTest ringAt) supplyPart1042To1089 71 := certify_join supplyCert1042 supplyPart1065To1089Proof

def supplyPart996To1089 : Nat → Record := joined 46 supplyPart996To1019 supplyPart1042To1089

theorem supplyPart996To1089Proof : certified (rowTest ringAt) supplyPart996To1089 117 := certify_join supplyPart996To1019Proof supplyPart1042To1089Proof

def supplyPart910To1089 : Nat → Record := joined 86 supplyPart910To974 supplyPart996To1089

theorem supplyPart910To1089Proof : certified (rowTest ringAt) supplyPart910To1089 203 := certify_join supplyPart910To974Proof supplyPart996To1089Proof

def supplyPart737To1089 : Nat → Record := joined 173 supplyPart737To890 supplyPart910To1089

theorem supplyPart737To1089Proof : certified (rowTest ringAt) supplyPart737To1089 376 := certify_join supplyPart737To890Proof supplyPart910To1089Proof

def supplyPart444To1089 : Nat → Record := joined 293 supplyPart444To719 supplyPart737To1089

theorem supplyPart444To1089Proof : certified (rowTest ringAt) supplyPart444To1089 669 := certify_join supplyPart444To719Proof supplyPart737To1089Proof

def supplyPart0To1089 : Nat → Record := joined 444 supplyPart0To429 supplyPart444To1089

theorem supplyPart0To1089Proof (seed : Start) : certified (rowTest ringAt) supplyPart0To1089 1113 := certify_join (supplyPart0To429Proof seed) supplyPart444To1089Proof

theorem supplyCert1113 : certified (rowTest ringAt) rowSet1113 25 := certify_block (f:=rowSet1113) (u:=(rowTest ringAt)) accepted1113

theorem supplyCert1138 : certified (rowTest ringAt) rowSet1138 25 := certify_block (f:=rowSet1138) (u:=(rowTest ringAt)) accepted1138

def supplyPart1113To1138 : Nat → Record := joined 25 rowSet1113 rowSet1138

theorem supplyPart1113To1138Proof : certified (rowTest ringAt) supplyPart1113To1138 50 := certify_join supplyCert1113 supplyCert1138

theorem supplyCert1163 : certified (rowTest ringAt) rowSet1163 25 := certify_block (f:=rowSet1163) (u:=(rowTest ringAt)) accepted1163

theorem supplyCert1188 : certified (rowTest ringAt) rowSet1188 26 := certify_block (f:=rowSet1188) (u:=(rowTest ringAt)) accepted1188

def supplyPart1163To1188 : Nat → Record := joined 25 rowSet1163 rowSet1188

theorem supplyPart1163To1188Proof : certified (rowTest ringAt) supplyPart1163To1188 51 := certify_join supplyCert1163 supplyCert1188

def supplyPart1113To1188 : Nat → Record := joined 50 supplyPart1113To1138 supplyPart1163To1188

theorem supplyPart1113To1188Proof : certified (rowTest ringAt) supplyPart1113To1188 101 := certify_join supplyPart1113To1138Proof supplyPart1163To1188Proof

theorem supplyCert1214 : certified (rowTest ringAt) rowSet1214 26 := certify_block (f:=rowSet1214) (u:=(rowTest ringAt)) accepted1214

theorem supplyCert1240 : certified (rowTest ringAt) rowSet1240 27 := certify_block (f:=rowSet1240) (u:=(rowTest ringAt)) accepted1240

def supplyPart1214To1240 : Nat → Record := joined 26 rowSet1214 rowSet1240

theorem supplyPart1214To1240Proof : certified (rowTest ringAt) supplyPart1214To1240 53 := certify_join supplyCert1214 supplyCert1240

theorem supplyCert1267 : certified (rowTest ringAt) rowSet1267 27 := certify_block (f:=rowSet1267) (u:=(rowTest ringAt)) accepted1267

theorem supplyCert1294 : certified (rowTest ringAt) rowSet1294 27 := certify_block (f:=rowSet1294) (u:=(rowTest ringAt)) accepted1294

def supplyPart1267To1294 : Nat → Record := joined 27 rowSet1267 rowSet1294

theorem supplyPart1267To1294Proof : certified (rowTest ringAt) supplyPart1267To1294 54 := certify_join supplyCert1267 supplyCert1294

def supplyPart1214To1294 : Nat → Record := joined 53 supplyPart1214To1240 supplyPart1267To1294

theorem supplyPart1214To1294Proof : certified (rowTest ringAt) supplyPart1214To1294 107 := certify_join supplyPart1214To1240Proof supplyPart1267To1294Proof

def supplyPart1113To1294 : Nat → Record := joined 101 supplyPart1113To1188 supplyPart1214To1294

theorem supplyPart1113To1294Proof : certified (rowTest ringAt) supplyPart1113To1294 208 := certify_join supplyPart1113To1188Proof supplyPart1214To1294Proof

theorem supplyCert1321 : certified (rowTest ringAt) rowSet1321 28 := certify_block (f:=rowSet1321) (u:=(rowTest ringAt)) accepted1321

theorem supplyCert1349 : certified (rowTest ringAt) rowSet1349 28 := certify_block (f:=rowSet1349) (u:=(rowTest ringAt)) accepted1349

def supplyPart1321To1349 : Nat → Record := joined 28 rowSet1321 rowSet1349

theorem supplyPart1321To1349Proof : certified (rowTest ringAt) supplyPart1321To1349 56 := certify_join supplyCert1321 supplyCert1349

theorem supplyCert1377 : certified (rowTest ringAt) rowSet1377 29 := certify_block (f:=rowSet1377) (u:=(rowTest ringAt)) accepted1377

theorem supplyCert1406 : certified (rowTest ringAt) rowSet1406 29 := certify_block (f:=rowSet1406) (u:=(rowTest ringAt)) accepted1406

def supplyPart1377To1406 : Nat → Record := joined 29 rowSet1377 rowSet1406

theorem supplyPart1377To1406Proof : certified (rowTest ringAt) supplyPart1377To1406 58 := certify_join supplyCert1377 supplyCert1406

def supplyPart1321To1406 : Nat → Record := joined 56 supplyPart1321To1349 supplyPart1377To1406

theorem supplyPart1321To1406Proof : certified (rowTest ringAt) supplyPart1321To1406 114 := certify_join supplyPart1321To1349Proof supplyPart1377To1406Proof

theorem supplyCert1435 : certified (rowTest ringAt) rowSet1435 30 := certify_block (f:=rowSet1435) (u:=(rowTest ringAt)) accepted1435

theorem supplyCert1465 : certified (rowTest ringAt) rowSet1465 30 := certify_block (f:=rowSet1465) (u:=(rowTest ringAt)) accepted1465

def supplyPart1435To1465 : Nat → Record := joined 30 rowSet1435 rowSet1465

theorem supplyPart1435To1465Proof : certified (rowTest ringAt) supplyPart1435To1465 60 := certify_join supplyCert1435 supplyCert1465

theorem supplyCert1495 : certified (rowTest ringAt) rowSet1495 31 := certify_block (f:=rowSet1495) (u:=(rowTest ringAt)) accepted1495

theorem supplyCert1526 : certified (rowTest ringAt) rowSet1526 32 := certify_block (f:=rowSet1526) (u:=(rowTest ringAt)) accepted1526

theorem supplyCert1558 : certified (rowTest ringAt) rowSet1558 33 := certify_block (f:=rowSet1558) (u:=(rowTest ringAt)) accepted1558

def supplyPart1526To1558 : Nat → Record := joined 32 rowSet1526 rowSet1558

theorem supplyPart1526To1558Proof : certified (rowTest ringAt) supplyPart1526To1558 65 := certify_join supplyCert1526 supplyCert1558

def supplyPart1495To1558 : Nat → Record := joined 31 rowSet1495 supplyPart1526To1558

theorem supplyPart1495To1558Proof : certified (rowTest ringAt) supplyPart1495To1558 96 := certify_join supplyCert1495 supplyPart1526To1558Proof

def supplyPart1435To1558 : Nat → Record := joined 60 supplyPart1435To1465 supplyPart1495To1558

theorem supplyPart1435To1558Proof : certified (rowTest ringAt) supplyPart1435To1558 156 := certify_join supplyPart1435To1465Proof supplyPart1495To1558Proof

def supplyPart1321To1558 : Nat → Record := joined 114 supplyPart1321To1406 supplyPart1435To1558

theorem supplyPart1321To1558Proof : certified (rowTest ringAt) supplyPart1321To1558 270 := certify_join supplyPart1321To1406Proof supplyPart1435To1558Proof

def supplyPart1113To1558 : Nat → Record := joined 208 supplyPart1113To1294 supplyPart1321To1558

theorem supplyPart1113To1558Proof : certified (rowTest ringAt) supplyPart1113To1558 478 := certify_join supplyPart1113To1294Proof supplyPart1321To1558Proof

theorem supplyCert1591 : certified (rowTest ringAt) rowSet1591 33 := certify_block (f:=rowSet1591) (u:=(rowTest ringAt)) accepted1591

theorem supplyCert1624 : certified (rowTest ringAt) rowSet1624 34 := certify_block (f:=rowSet1624) (u:=(rowTest ringAt)) accepted1624

def supplyPart1591To1624 : Nat → Record := joined 33 rowSet1591 rowSet1624

theorem supplyPart1591To1624Proof : certified (rowTest ringAt) supplyPart1591To1624 67 := certify_join supplyCert1591 supplyCert1624

theorem supplyCert1658 : certified (rowTest ringAt) rowSet1658 35 := certify_block (f:=rowSet1658) (u:=(rowTest ringAt)) accepted1658

theorem supplyCert1693 : certified (rowTest ringAt) rowSet1693 36 := certify_block (f:=rowSet1693) (u:=(rowTest ringAt)) accepted1693

def supplyPart1658To1693 : Nat → Record := joined 35 rowSet1658 rowSet1693

theorem supplyPart1658To1693Proof : certified (rowTest ringAt) supplyPart1658To1693 71 := certify_join supplyCert1658 supplyCert1693

def supplyPart1591To1693 : Nat → Record := joined 67 supplyPart1591To1624 supplyPart1658To1693

theorem supplyPart1591To1693Proof : certified (rowTest ringAt) supplyPart1591To1693 138 := certify_join supplyPart1591To1624Proof supplyPart1658To1693Proof

theorem supplyCert1729 : certified (rowTest ringAt) rowSet1729 37 := certify_block (f:=rowSet1729) (u:=(rowTest ringAt)) accepted1729

theorem supplyCert1766 : certified (rowTest ringAt) rowSet1766 38 := certify_block (f:=rowSet1766) (u:=(rowTest ringAt)) accepted1766

def supplyPart1729To1766 : Nat → Record := joined 37 rowSet1729 rowSet1766

theorem supplyPart1729To1766Proof : certified (rowTest ringAt) supplyPart1729To1766 75 := certify_join supplyCert1729 supplyCert1766

theorem supplyCert1804 : certified (rowTest ringAt) rowSet1804 39 := certify_block (f:=rowSet1804) (u:=(rowTest ringAt)) accepted1804

theorem supplyCert1843 : certified (rowTest ringAt) rowSet1843 40 := certify_block (f:=rowSet1843) (u:=(rowTest ringAt)) accepted1843

theorem supplyCert1883 : certified (rowTest ringAt) rowSet1883 41 := certify_block (f:=rowSet1883) (u:=(rowTest ringAt)) accepted1883

def supplyPart1843To1883 : Nat → Record := joined 40 rowSet1843 rowSet1883

theorem supplyPart1843To1883Proof : certified (rowTest ringAt) supplyPart1843To1883 81 := certify_join supplyCert1843 supplyCert1883

def supplyPart1804To1883 : Nat → Record := joined 39 rowSet1804 supplyPart1843To1883

theorem supplyPart1804To1883Proof : certified (rowTest ringAt) supplyPart1804To1883 120 := certify_join supplyCert1804 supplyPart1843To1883Proof

def supplyPart1729To1883 : Nat → Record := joined 75 supplyPart1729To1766 supplyPart1804To1883

theorem supplyPart1729To1883Proof : certified (rowTest ringAt) supplyPart1729To1883 195 := certify_join supplyPart1729To1766Proof supplyPart1804To1883Proof

def supplyPart1591To1883 : Nat → Record := joined 138 supplyPart1591To1693 supplyPart1729To1883

theorem supplyPart1591To1883Proof : certified (rowTest ringAt) supplyPart1591To1883 333 := certify_join supplyPart1591To1693Proof supplyPart1729To1883Proof

theorem supplyCert1924 : certified (rowTest ringAt) rowSet1924 42 := certify_block (f:=rowSet1924) (u:=(rowTest ringAt)) accepted1924

theorem supplyCert1966 : certified (rowTest ringAt) rowSet1966 43 := certify_block (f:=rowSet1966) (u:=(rowTest ringAt)) accepted1966

def supplyPart1924To1966 : Nat → Record := joined 42 rowSet1924 rowSet1966

theorem supplyPart1924To1966Proof : certified (rowTest ringAt) supplyPart1924To1966 85 := certify_join supplyCert1924 supplyCert1966

theorem supplyCert2009 : certified (rowTest ringAt) rowSet2009 44 := certify_block (f:=rowSet2009) (u:=(rowTest ringAt)) accepted2009

theorem supplyCert2053 : certified (rowTest ringAt) rowSet2053 45 := certify_block (f:=rowSet2053) (u:=(rowTest ringAt)) accepted2053

def supplyPart2009To2053 : Nat → Record := joined 44 rowSet2009 rowSet2053

theorem supplyPart2009To2053Proof : certified (rowTest ringAt) supplyPart2009To2053 89 := certify_join supplyCert2009 supplyCert2053

def supplyPart1924To2053 : Nat → Record := joined 85 supplyPart1924To1966 supplyPart2009To2053

theorem supplyPart1924To2053Proof : certified (rowTest ringAt) supplyPart1924To2053 174 := certify_join supplyPart1924To1966Proof supplyPart2009To2053Proof

theorem supplyCert2098 : certified (rowTest ringAt) rowSet2098 46 := certify_block (f:=rowSet2098) (u:=(rowTest ringAt)) accepted2098

theorem supplyCert2144 : certified (rowTest ringAt) rowSet2144 47 := certify_block (f:=rowSet2144) (u:=(rowTest ringAt)) accepted2144

def supplyPart2098To2144 : Nat → Record := joined 46 rowSet2098 rowSet2144

theorem supplyPart2098To2144Proof : certified (rowTest ringAt) supplyPart2098To2144 93 := certify_join supplyCert2098 supplyCert2144

theorem supplyCert2191 : certified (rowTest ringAt) rowSet2191 49 := certify_block (f:=rowSet2191) (u:=(rowTest ringAt)) accepted2191

theorem supplyCert2240 : certified (rowTest ringAt) rowSet2240 50 := certify_block (f:=rowSet2240) (u:=(rowTest ringAt)) accepted2240

theorem supplyCert2290 : certified (rowTest ringAt) rowSet2290 52 := certify_block (f:=rowSet2290) (u:=(rowTest ringAt)) accepted2290

def supplyPart2240To2290 : Nat → Record := joined 50 rowSet2240 rowSet2290

theorem supplyPart2240To2290Proof : certified (rowTest ringAt) supplyPart2240To2290 102 := certify_join supplyCert2240 supplyCert2290

def supplyPart2191To2290 : Nat → Record := joined 49 rowSet2191 supplyPart2240To2290

theorem supplyPart2191To2290Proof : certified (rowTest ringAt) supplyPart2191To2290 151 := certify_join supplyCert2191 supplyPart2240To2290Proof

def supplyPart2098To2290 : Nat → Record := joined 93 supplyPart2098To2144 supplyPart2191To2290

theorem supplyPart2098To2290Proof : certified (rowTest ringAt) supplyPart2098To2290 244 := certify_join supplyPart2098To2144Proof supplyPart2191To2290Proof

def supplyPart1924To2290 : Nat → Record := joined 174 supplyPart1924To2053 supplyPart2098To2290

theorem supplyPart1924To2290Proof : certified (rowTest ringAt) supplyPart1924To2290 418 := certify_join supplyPart1924To2053Proof supplyPart2098To2290Proof

def supplyPart1591To2290 : Nat → Record := joined 333 supplyPart1591To1883 supplyPart1924To2290

theorem supplyPart1591To2290Proof : certified (rowTest ringAt) supplyPart1591To2290 751 := certify_join supplyPart1591To1883Proof supplyPart1924To2290Proof

def supplyPart1113To2290 : Nat → Record := joined 478 supplyPart1113To1558 supplyPart1591To2290

theorem supplyPart1113To2290Proof : certified (rowTest ringAt) supplyPart1113To2290 1229 := certify_join supplyPart1113To1558Proof supplyPart1591To2290Proof

theorem supplyCert2342 : certified (rowTest ringAt) rowSet2342 54 := certify_block (f:=rowSet2342) (u:=(rowTest ringAt)) accepted2342

theorem supplyCert2396 : certified (rowTest ringAt) rowSet2396 56 := certify_block (f:=rowSet2396) (u:=(rowTest ringAt)) accepted2396

def supplyPart2342To2396 : Nat → Record := joined 54 rowSet2342 rowSet2396

theorem supplyPart2342To2396Proof : certified (rowTest ringAt) supplyPart2342To2396 110 := certify_join supplyCert2342 supplyCert2396

theorem supplyCert2452 : certified (rowTest ringAt) rowSet2452 58 := certify_block (f:=rowSet2452) (u:=(rowTest ringAt)) accepted2452

theorem supplyCert2510 : certified (rowTest ringAt) rowSet2510 60 := certify_block (f:=rowSet2510) (u:=(rowTest ringAt)) accepted2510

def supplyPart2452To2510 : Nat → Record := joined 58 rowSet2452 rowSet2510

theorem supplyPart2452To2510Proof : certified (rowTest ringAt) supplyPart2452To2510 118 := certify_join supplyCert2452 supplyCert2510

def supplyPart2342To2510 : Nat → Record := joined 110 supplyPart2342To2396 supplyPart2452To2510

theorem supplyPart2342To2510Proof : certified (rowTest ringAt) supplyPart2342To2510 228 := certify_join supplyPart2342To2396Proof supplyPart2452To2510Proof

theorem supplyCert2570 : certified (rowTest ringAt) rowSet2570 62 := certify_block (f:=rowSet2570) (u:=(rowTest ringAt)) accepted2570

theorem supplyCert2632 : certified (rowTest ringAt) rowSet2632 64 := certify_block (f:=rowSet2632) (u:=(rowTest ringAt)) accepted2632

def supplyPart2570To2632 : Nat → Record := joined 62 rowSet2570 rowSet2632

theorem supplyPart2570To2632Proof : certified (rowTest ringAt) supplyPart2570To2632 126 := certify_join supplyCert2570 supplyCert2632

theorem supplyCert2696 : certified (rowTest ringAt) rowSet2696 64 := certify_block (f:=rowSet2696) (u:=(rowTest ringAt)) accepted2696

theorem supplyCert2760 : certified (rowTest ringAt) rowSet2760 64 := certify_block (f:=rowSet2760) (u:=(rowTest ringAt)) accepted2760

theorem supplyCert2824 : certified (rowTest ringAt) rowSet2824 64 := certify_block (f:=rowSet2824) (u:=(rowTest ringAt)) accepted2824

def supplyPart2760To2824 : Nat → Record := joined 64 rowSet2760 rowSet2824

theorem supplyPart2760To2824Proof : certified (rowTest ringAt) supplyPart2760To2824 128 := certify_join supplyCert2760 supplyCert2824

def supplyPart2696To2824 : Nat → Record := joined 64 rowSet2696 supplyPart2760To2824

theorem supplyPart2696To2824Proof : certified (rowTest ringAt) supplyPart2696To2824 192 := certify_join supplyCert2696 supplyPart2760To2824Proof

def supplyPart2570To2824 : Nat → Record := joined 126 supplyPart2570To2632 supplyPart2696To2824

theorem supplyPart2570To2824Proof : certified (rowTest ringAt) supplyPart2570To2824 318 := certify_join supplyPart2570To2632Proof supplyPart2696To2824Proof

def supplyPart2342To2824 : Nat → Record := joined 228 supplyPart2342To2510 supplyPart2570To2824

theorem supplyPart2342To2824Proof : certified (rowTest ringAt) supplyPart2342To2824 546 := certify_join supplyPart2342To2510Proof supplyPart2570To2824Proof

theorem supplyCert2888 : certified (rowTest ringAt) rowSet2888 64 := certify_block (f:=rowSet2888) (u:=(rowTest ringAt)) accepted2888

theorem supplyCert2952 : certified (rowTest ringAt) rowSet2952 64 := certify_block (f:=rowSet2952) (u:=(rowTest ringAt)) accepted2952

def supplyPart2888To2952 : Nat → Record := joined 64 rowSet2888 rowSet2952

theorem supplyPart2888To2952Proof : certified (rowTest ringAt) supplyPart2888To2952 128 := certify_join supplyCert2888 supplyCert2952

theorem supplyCert3016 : certified (rowTest ringAt) rowSet3016 64 := certify_block (f:=rowSet3016) (u:=(rowTest ringAt)) accepted3016

theorem supplyCert3080 : certified (rowTest ringAt) rowSet3080 64 := certify_block (f:=rowSet3080) (u:=(rowTest ringAt)) accepted3080

def supplyPart3016To3080 : Nat → Record := joined 64 rowSet3016 rowSet3080

theorem supplyPart3016To3080Proof : certified (rowTest ringAt) supplyPart3016To3080 128 := certify_join supplyCert3016 supplyCert3080

def supplyPart2888To3080 : Nat → Record := joined 128 supplyPart2888To2952 supplyPart3016To3080

theorem supplyPart2888To3080Proof : certified (rowTest ringAt) supplyPart2888To3080 256 := certify_join supplyPart2888To2952Proof supplyPart3016To3080Proof

theorem supplyCert3144 : certified (rowTest ringAt) rowSet3144 64 := certify_block (f:=rowSet3144) (u:=(rowTest ringAt)) accepted3144

theorem supplyCert3208 : certified (rowTest ringAt) rowSet3208 64 := certify_block (f:=rowSet3208) (u:=(rowTest ringAt)) accepted3208

def supplyPart3144To3208 : Nat → Record := joined 64 rowSet3144 rowSet3208

theorem supplyPart3144To3208Proof : certified (rowTest ringAt) supplyPart3144To3208 128 := certify_join supplyCert3144 supplyCert3208

theorem supplyCert3272 : certified (rowTest ringAt) rowSet3272 64 := certify_block (f:=rowSet3272) (u:=(rowTest ringAt)) accepted3272

theorem supplyCert3336 : certified (rowTest ringAt) rowSet3336 64 := certify_block (f:=rowSet3336) (u:=(rowTest ringAt)) accepted3336

theorem supplyCert3400 : certified (rowTest ringAt) rowSet3400 64 := certify_block (f:=rowSet3400) (u:=(rowTest ringAt)) accepted3400

def supplyPart3336To3400 : Nat → Record := joined 64 rowSet3336 rowSet3400

theorem supplyPart3336To3400Proof : certified (rowTest ringAt) supplyPart3336To3400 128 := certify_join supplyCert3336 supplyCert3400

def supplyPart3272To3400 : Nat → Record := joined 64 rowSet3272 supplyPart3336To3400

theorem supplyPart3272To3400Proof : certified (rowTest ringAt) supplyPart3272To3400 192 := certify_join supplyCert3272 supplyPart3336To3400Proof

def supplyPart3144To3400 : Nat → Record := joined 128 supplyPart3144To3208 supplyPart3272To3400

theorem supplyPart3144To3400Proof : certified (rowTest ringAt) supplyPart3144To3400 320 := certify_join supplyPart3144To3208Proof supplyPart3272To3400Proof

def supplyPart2888To3400 : Nat → Record := joined 256 supplyPart2888To3080 supplyPart3144To3400

theorem supplyPart2888To3400Proof : certified (rowTest ringAt) supplyPart2888To3400 576 := certify_join supplyPart2888To3080Proof supplyPart3144To3400Proof

def supplyPart2342To3400 : Nat → Record := joined 546 supplyPart2342To2824 supplyPart2888To3400

theorem supplyPart2342To3400Proof : certified (rowTest ringAt) supplyPart2342To3400 1122 := certify_join supplyPart2342To2824Proof supplyPart2888To3400Proof

theorem supplyCert3464 : certified (rowTest ringAt) rowSet3464 64 := certify_block (f:=rowSet3464) (u:=(rowTest ringAt)) accepted3464

theorem supplyCert3528 : certified (rowTest ringAt) rowSet3528 64 := certify_block (f:=rowSet3528) (u:=(rowTest ringAt)) accepted3528

def supplyPart3464To3528 : Nat → Record := joined 64 rowSet3464 rowSet3528

theorem supplyPart3464To3528Proof : certified (rowTest ringAt) supplyPart3464To3528 128 := certify_join supplyCert3464 supplyCert3528

theorem supplyCert3592 : certified (rowTest ringAt) rowSet3592 64 := certify_block (f:=rowSet3592) (u:=(rowTest ringAt)) accepted3592

theorem supplyCert3656 : certified (rowTest ringAt) rowSet3656 64 := certify_block (f:=rowSet3656) (u:=(rowTest ringAt)) accepted3656

def supplyPart3592To3656 : Nat → Record := joined 64 rowSet3592 rowSet3656

theorem supplyPart3592To3656Proof : certified (rowTest ringAt) supplyPart3592To3656 128 := certify_join supplyCert3592 supplyCert3656

def supplyPart3464To3656 : Nat → Record := joined 128 supplyPart3464To3528 supplyPart3592To3656

theorem supplyPart3464To3656Proof : certified (rowTest ringAt) supplyPart3464To3656 256 := certify_join supplyPart3464To3528Proof supplyPart3592To3656Proof

theorem supplyCert3720 : certified (rowTest ringAt) rowSet3720 64 := certify_block (f:=rowSet3720) (u:=(rowTest ringAt)) accepted3720

theorem supplyCert3784 : certified (rowTest ringAt) rowSet3784 64 := certify_block (f:=rowSet3784) (u:=(rowTest ringAt)) accepted3784

def supplyPart3720To3784 : Nat → Record := joined 64 rowSet3720 rowSet3784

theorem supplyPart3720To3784Proof : certified (rowTest ringAt) supplyPart3720To3784 128 := certify_join supplyCert3720 supplyCert3784

theorem supplyCert3848 : certified (rowTest ringAt) rowSet3848 64 := certify_block (f:=rowSet3848) (u:=(rowTest ringAt)) accepted3848

theorem supplyCert3912 : certified (rowTest ringAt) rowSet3912 64 := certify_block (f:=rowSet3912) (u:=(rowTest ringAt)) accepted3912

theorem supplyCert3976 : certified (rowTest ringAt) rowSet3976 64 := certify_block (f:=rowSet3976) (u:=(rowTest ringAt)) accepted3976

def supplyPart3912To3976 : Nat → Record := joined 64 rowSet3912 rowSet3976

theorem supplyPart3912To3976Proof : certified (rowTest ringAt) supplyPart3912To3976 128 := certify_join supplyCert3912 supplyCert3976

def supplyPart3848To3976 : Nat → Record := joined 64 rowSet3848 supplyPart3912To3976

theorem supplyPart3848To3976Proof : certified (rowTest ringAt) supplyPart3848To3976 192 := certify_join supplyCert3848 supplyPart3912To3976Proof

def supplyPart3720To3976 : Nat → Record := joined 128 supplyPart3720To3784 supplyPart3848To3976

theorem supplyPart3720To3976Proof : certified (rowTest ringAt) supplyPart3720To3976 320 := certify_join supplyPart3720To3784Proof supplyPart3848To3976Proof

def supplyPart3464To3976 : Nat → Record := joined 256 supplyPart3464To3656 supplyPart3720To3976

theorem supplyPart3464To3976Proof : certified (rowTest ringAt) supplyPart3464To3976 576 := certify_join supplyPart3464To3656Proof supplyPart3720To3976Proof

theorem supplyCert4040 : certified (rowTest ringAt) rowSet4040 64 := certify_block (f:=rowSet4040) (u:=(rowTest ringAt)) accepted4040

theorem supplyCert4104 : certified (rowTest ringAt) rowSet4104 64 := certify_block (f:=rowSet4104) (u:=(rowTest ringAt)) accepted4104

def supplyPart4040To4104 : Nat → Record := joined 64 rowSet4040 rowSet4104

theorem supplyPart4040To4104Proof : certified (rowTest ringAt) supplyPart4040To4104 128 := certify_join supplyCert4040 supplyCert4104

theorem supplyCert4168 : certified (rowTest ringAt) rowSet4168 64 := certify_block (f:=rowSet4168) (u:=(rowTest ringAt)) accepted4168

theorem supplyCert4232 : certified (rowTest ringAt) rowSet4232 64 := certify_block (f:=rowSet4232) (u:=(rowTest ringAt)) accepted4232

def supplyPart4168To4232 : Nat → Record := joined 64 rowSet4168 rowSet4232

theorem supplyPart4168To4232Proof : certified (rowTest ringAt) supplyPart4168To4232 128 := certify_join supplyCert4168 supplyCert4232

def supplyPart4040To4232 : Nat → Record := joined 128 supplyPart4040To4104 supplyPart4168To4232

theorem supplyPart4040To4232Proof : certified (rowTest ringAt) supplyPart4040To4232 256 := certify_join supplyPart4040To4104Proof supplyPart4168To4232Proof

theorem supplyCert4296 : certified (rowTest ringAt) rowSet4296 64 := certify_block (f:=rowSet4296) (u:=(rowTest ringAt)) accepted4296

theorem supplyCert4360 : certified (rowTest ringAt) rowSet4360 64 := certify_block (f:=rowSet4360) (u:=(rowTest ringAt)) accepted4360

def supplyPart4296To4360 : Nat → Record := joined 64 rowSet4296 rowSet4360

theorem supplyPart4296To4360Proof : certified (rowTest ringAt) supplyPart4296To4360 128 := certify_join supplyCert4296 supplyCert4360

theorem supplyCert4424 : certified (rowTest ringAt) rowSet4424 64 := certify_block (f:=rowSet4424) (u:=(rowTest ringAt)) accepted4424

theorem supplyCert4488 : certified (rowTest ringAt) rowSet4488 64 := certify_block (f:=rowSet4488) (u:=(rowTest ringAt)) accepted4488

theorem supplyCert4552 : certified (rowTest ringAt) rowSet4552 12 := certify_block (f:=rowSet4552) (u:=(rowTest ringAt)) accepted4552

def supplyPart4488To4552 : Nat → Record := joined 64 rowSet4488 rowSet4552

theorem supplyPart4488To4552Proof : certified (rowTest ringAt) supplyPart4488To4552 76 := certify_join supplyCert4488 supplyCert4552

def supplyPart4424To4552 : Nat → Record := joined 64 rowSet4424 supplyPart4488To4552

theorem supplyPart4424To4552Proof : certified (rowTest ringAt) supplyPart4424To4552 140 := certify_join supplyCert4424 supplyPart4488To4552Proof

def supplyPart4296To4552 : Nat → Record := joined 128 supplyPart4296To4360 supplyPart4424To4552

theorem supplyPart4296To4552Proof : certified (rowTest ringAt) supplyPart4296To4552 268 := certify_join supplyPart4296To4360Proof supplyPart4424To4552Proof

def supplyPart4040To4552 : Nat → Record := joined 256 supplyPart4040To4232 supplyPart4296To4552

theorem supplyPart4040To4552Proof : certified (rowTest ringAt) supplyPart4040To4552 524 := certify_join supplyPart4040To4232Proof supplyPart4296To4552Proof

def supplyPart3464To4552 : Nat → Record := joined 576 supplyPart3464To3976 supplyPart4040To4552

theorem supplyPart3464To4552Proof : certified (rowTest ringAt) supplyPart3464To4552 1100 := certify_join supplyPart3464To3976Proof supplyPart4040To4552Proof

def supplyPart2342To4552 : Nat → Record := joined 1122 supplyPart2342To3400 supplyPart3464To4552

theorem supplyPart2342To4552Proof : certified (rowTest ringAt) supplyPart2342To4552 2222 := certify_join supplyPart2342To3400Proof supplyPart3464To4552Proof

def supplyPart1113To4552 : Nat → Record := joined 1229 supplyPart1113To2290 supplyPart2342To4552

theorem supplyPart1113To4552Proof : certified (rowTest ringAt) supplyPart1113To4552 3451 := certify_join supplyPart1113To2290Proof supplyPart2342To4552Proof

def supplyPart0To4552 : Nat → Record := joined 1113 supplyPart0To1089 supplyPart1113To4552

theorem supplyPart0To4552Proof (seed : Start) : certified (rowTest ringAt) supplyPart0To4552 4564 := certify_join (supplyPart0To1089Proof seed) supplyPart1113To4552Proof

def supplyAt (i : Nat) := supplyPart0To4552 (i%4564)

theorem supplyProof (seed : Start) (i : Nat) : (rowTest ringAt) (supplyAt i) = true := certify_loop (supplyPart0To4552Proof seed) (by decide) i

end Wits.Gaussian.V14.Geo.Bare
