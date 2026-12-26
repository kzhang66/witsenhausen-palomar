/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKHeights

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 50000
set_option maxHeartbeats 250000000
set_option Elab.async false

def arcScale : ℕ := 800000000000000000000

def cutZ : Fin 14 → ℤ := ![
  -39520000000000000000000,
  -32297330490771480672000,
  -25577677512590724224800,
  -19335072991225376508000,
  -13497853696644266336800,
  -7970888244359899940800,
  -2635699698814602672800,
  2635699698814625328000,
  7970888244359954555200,
  13497853696644348471200,
  19335072991225487465600,
  25577677512590866040800,
  32297330490771661380800,
  39520000000000000000000]

def centerN : Fin 13 → ℕ := ![
  4219865245248359439200,
  11195405088009994233600,
  17664744769850996535200,
  23690090318322190964800,
  29350059675591162408000,
  34745440836752286842400,
  40000000000000016924000,
  45254559163247757460800,
  50649940324408905016800,
  56309909681677898957600,
  62335255230149127859200,
  68804594911990157811200,
  75780134754751853474400]

def bottomZ : Fin 14 → ℤ := ![
  -626657068657750125603909599644,
  -626657068657749701898721616684,
  -626657068557036178529344863898,
  -626656230879761462657937492376,
  -626194301455599199508591483222,
  -597676753982097592691069340069,
  -307266071938403719855560512618,
  306928024082087754220119458451,
  597619079894527605249428672324,
  626192886954193260739894686288,
  626656227335333757653650162647,
  626657068556481024286301288468,
  626657068657749698972014869204,
  626657068657750125603909332609]

def topZ : Fin 14 → ℤ := ![
  -626657068657750125603909332609,
  -626657068657749698972014869204,
  -626657068556481024286301288468,
  -626656227335333757653650162647,
  -626192886954193260739894686288,
  -597619079894527605249428672324,
  -306928024082087754220119458451,
  307266071938403719855560512618,
  597676753982097592691069340069,
  626194301455599199508591483222,
  626656230879761462657937492376,
  626657068557036178529344863898,
  626657068657749701898721616684,
  626657068657750125603909599644]

def loN : Fin 13 → ℕ := ![
  423705187715925,
  100713520442670005306,
  837676719561628363796092,
  461925879734558145058679425,
  28516132972095668048825346219,
  290353007956123885393868159706,
  613856048164175508440238916902,
  290353007956123885393868159706,
  28516132972095668048825346219,
  461925879734558145058679425,
  837676719561628363796092,
  100713520442670005306,
  423705187715925]

def hiN : Fin 13 → ℕ := ![
  426631894730440,
  101268677612420328216,
  841221702420875694701251,
  463343925568201918042806088,
  28575221561071594259162810898,
  290748729900009838470949881618,
  614532143876807439711121025236,
  290748729900009838470949881618,
  28575221561071594259162810898,
  463343925568201918042806088,
  841221702420875694701251,
  101268677612420328216,
  426631894730440]


def cutRef (i : Fin 14) := (cutZ i:ℝ)/arcScale
def centerRef (i : Fin 13) := (centerN i:ℝ)/arcScale - 50

theorem bracket_all (i : Fin 14) (x : ℝ) (hx : |x-cutRef i| ≤ 0.0021) :
    withinHeight x (bottomZ i) (topZ i) := by
  rw [abs_le] at hx
  fin_cases i
  · refine low_side area_node_0 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine low_side area_node_1 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine low_side area_node_2 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine low_side area_node_3 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine low_side area_node_4 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine low_side area_node_5 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine low_side area_node_6 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine high_side area_node_6 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine high_side area_node_5 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine high_side area_node_4 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine high_side area_node_3 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine high_side area_node_2 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine high_side area_node_1 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith
  · refine high_side area_node_0 ?_ ?_ <;>
      norm_num [valH,gridH,cutRef,cutZ,arcScale] at hx ⊢ <;> linarith

theorem mass_subtract :
    ∀ i : Fin 13, (loN i:ℤ) ≤ bottomZ i.succ-topZ i.castSucc ∧
      topZ i.succ-bottomZ i.castSucc ≤ (hiN i:ℤ) ∧ 0 < loN i := by decide +kernel

def cellMass (t : Fin 14 → ℝ) (i : Fin 13) := physicalMass (t i.castSucc) (t i.succ)

def nearCuts (t : Fin 14 → ℝ) : Prop := ∀ i, |t i-cutRef i| ≤ 0.0021
def boxedMass (m : Fin 13 → ℝ) : Prop :=
  ∀ i, massUnit*loN i ≤ m i ∧ m i ≤ massUnit*hiN i

theorem true_bounds {t : Fin 14 → ℝ} (ht : nearCuts t) : boxedMass (cellMass t) := by
  intro i
  exact mass_between (bracket_all _ _ (ht i.castSucc)) (bracket_all _ _ (ht i.succ))
    (loN i) (hiN i) (mass_subtract i).1 (mass_subtract i).2.1

end Wits.Gaussian.V13.FixedPath
