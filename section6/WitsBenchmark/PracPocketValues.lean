/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketRaw_M
public import WitsBenchmark.PracInPdf
public import WitsBenchmark.PracRiseRound_M
public import WitsBenchmark.PracPacketBound

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low Low.Rise Low.Incoming
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} {f : Spec}
variable {i j : ℕ} {q u h : ℤ}

def mm (a : ℤ) := (a:ℝ)/1000
def micro (a : ℤ) := (a:ℝ)/1000000
def unit (a : ℤ) := (a:ℝ)/(2*10^24)
def mass (a : ℤ) := (a:ℝ)/(2*10^33)
def result (a : ℤ) := (a:ℝ)/(2*10^35)

structure Fits (f : Spec) (s : Side) (w : ℝ) : Prop where
  width : mm f.rad = w
  gap : mm f.gap = s.dist
  ratio : mm f.mult = s.ratio
  back : mm f.back = s.back

theorem near_id (f : Spec) (j : ℤ) :
    Rise.point (nearArg f j) = ((mm j+2*mm f.rad)^2-(max (mm f.gap-mm j) 0)^2)/2 := by
  unfold nearArg Rise.point mm
  simp only [Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_max,Int.cast_zero,Int.cast_ofNat,Int.cast_pow]
  rw [← sub_div,show max (((f.gap:ℝ)-j)/1000) 0 = max ((f.gap:ℝ)-j) 0/1000 by
    rw [← max_div_div_right (by norm_num : (0:ℝ) ≤ 1000),zero_div]]
  ring

theorem away_id (f : Spec) (i j : ℤ) :
    Rise.point (awayArg f i j) = ((mm j+2*mm f.rad)^2-(mm f.gap+mm i)^2)/2 := by
  unfold awayArg Rise.point mm;push_cast;ring

theorem L_factor (f : Spec) (j : ℤ) :
    (((max f.gap (j+1000)+2*f.rad)*f.mult:ℤ):ℝ)/((1000000:ℤ):ℝ) =
      (max (mm f.gap) (mm j+1)+2*mm f.rad)*mm f.mult := by
  unfold mm
  simp only [Int.cast_mul,Int.cast_add,Int.cast_max,Int.cast_ofNat]
  rw [show (j:ℝ)/1000+1=((j:ℝ)+1000)/1000 by ring,
    max_div_div_right (by norm_num : (0:ℝ) ≤ 1000)]
  ring

theorem N_factor (f : Spec) :
    (((f.gap+2*f.rad)*f.mult:ℤ):ℝ)/((1000000:ℤ):ℝ) =
      (mm f.gap+2*mm f.rad)*mm f.mult := by
  unfold mm;push_cast;ring

theorem lower_id (hf : Fits f s w) (hw : w ≤ 0.52) (j : ℤ) :
    micro (lowerArg f j) ≤ s.dist-s.back-w^2/(s.dist-2*w)-mm j := by
  have hs : 0 < ((f.gap-2*f.rad:ℤ):ℝ) := by
    have h1 := hf.width
    have h2 := hf.gap
    unfold mm at h1 h2
    push_cast
    linarith only [h1,h2,hw,s.far]
  have he := quotient_above (N:=1000*f.rad^2) hs
  unfold lowerArg micro
  rw [← hf.width,← hf.gap,← hf.back]
  unfold mm
  rw [Int.cast_sub,Int.cast_mul,Int.cast_sub,Int.cast_sub,Int.cast_ofNat]
  have hh : ((f.rad:ℝ)/1000)^2/((f.gap:ℝ)/1000-2*((f.rad:ℝ)/1000)) =
      (((1000*f.rad^2:ℤ):ℝ)/((f.gap-2*f.rad:ℤ):ℝ))/1000000 := by
    have hp : (f.gap:ℝ)-2*f.rad ≠ 0 := by push_cast at hs;linarith only [hs]
    push_cast
    rw [show (f.gap:ℝ)/1000-2*((f.rad:ℝ)/1000)=((f.gap:ℝ)-2*f.rad)/1000 by ring]
    field_simp;ring
  rw [hh]
  linarith only [he]

end Wits.Gaussian.Local.Scatter.Narrow
