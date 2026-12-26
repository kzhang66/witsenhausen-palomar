/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseCell

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def end7 (n : Fin 7) (b : Fin 14) := value7 n (initial b)
def rate7 (n : Fin 7) (b : Fin 14) := speed7 n (initial b)
def span7 (n : Fin 7) (i : Fin 13) := end7 n i.succ - end7 n i.castSucc
def coord7 (i : Fin 13) (w : Fin 14 → ℤ) (x d : ℤ) :=
  (w i.succ - w i.castSucc)*x+(w i.succ+w i.castSucc)*d

def ellNum (n : Fin 7) (i : Fin 13) (x d : ℤ) :=
  moving7 n i x d * d * span7 n i - coord7 i (rate7 n) x d * slope7 n i x d
def ellDen (n : Fin 7) (i : Fin 13) (d : ℤ) :=
  cellD d * d * span7 n i

theorem end_eq (n : Fin 7) (b : Fin 14) :
    phaseCut (τ7 n) b = (end7 n b:ℝ)/scale7 := value_cast n _

theorem rate_eq (n : Fin 7) (b : Fin 14) :
    argB (τ7 n) b = (rate7 n b:ℝ)/scale7 := by
  rw [argB,indexCut,speed_cast,Complex.ofReal_re]
  rfl

theorem span_eq (n : Fin 7) (i : Fin 13) :
    phaseLength (τ7 n) i = (span7 n i:ℝ)/scale7 := by
  rw [phaseLength,end_eq,end_eq,← sub_div,span7,Int.cast_sub]

theorem span7_pos (n : Fin 7) (i : Fin 13) : 0 < span7 n i := by
  have hh := wide_len (within7 n) i
  rw [span_eq] at hh
  have hp : (0:ℝ) < scale7 := by exact_mod_cast scale7_pos
  have := (lt_div_iff₀ hp).mp hh
  rw [zero_mul] at this
  exact_mod_cast this

theorem point_eq (n : Fin 7) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    pointW (phaseCut (τ7 n)) i (x/(d:ℝ)) =
    (coord7 i (end7 n) x d:ℝ)/(2*scale7*d) := by
  have hs : (0:ℝ) < scale7 := by exact_mod_cast scale7_pos
  have ha : (0:ℝ) < d := by exact_mod_cast hd
  simp only [pointW,spanW,end_eq,coord7]
  push_cast
  field_simp

theorem rate_point (n : Fin 7) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    argV (τ7 n) i (x/(d:ℝ)) =
    (coord7 i (rate7 n) x d:ℝ)/(2*scale7*d) := by
  have hs : (0:ℝ) < scale7 := by exact_mod_cast scale7_pos
  have ha : (0:ℝ) < d := by exact_mod_cast hd
  have hx := (argL_diff (τ7 n) i).unique
    ((argB_diff (τ7 n) i.succ).sub (argB_diff (τ7 n) i.castSucc))
  simp only [argV_affine,hx,rate_eq,coord7]
  push_cast
  field_simp

theorem ell_cast (n : Fin 7) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    argE (τ7 n) i (x/(d:ℝ)) = (ellNum n i x d:ℝ)/ellDen n i d := by
  have hs : (0:ℝ) < scale7 := by exact_mod_cast scale7_pos
  have ha : (0:ℝ) < d := by exact_mod_cast hd
  have hl : (0:ℝ) < span7 n i := by exact_mod_cast span7_pos n i
  have hc : (0:ℝ) < cellD d := by
    rw [cellD,Int.cast_mul,Int.cast_pow]
    positivity
  rw [ell_formula,moving_cast _ _ _ _ hd,rate_point _ _ _ _ hd,slope_cast _ _ _ _ hd,
    span_eq,ellNum,ellDen]
  push_cast
  field_simp

end Wits.Gaussian.V14.Phase
