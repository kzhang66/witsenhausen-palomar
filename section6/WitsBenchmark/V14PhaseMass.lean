/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAETrace_T

@[expose] public section

set_option exponentiation.threshold 2000

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def rawExp (x d : ℤ) : ℤ :=
  phaseSquare (phaseStage (-(x^2)*d430/(50*d^2*1024)) 82) 10
def rawSource (x d : ℤ) : ℤ := (c430:ℤ)*rawExp x d/(5*(d430:ℤ))
def lengthZ (i : Fin 13) := cutZ i.succ - cutZ i.castSucc
def rightEdge (k : Fin 14) := rawSource (cutZ k) arcScale
def pointDen : ℤ := 2*arcScale*meshScale
def pointNum (i : Fin 13) (j : Fin 48) :=
  lengthZ i * rootW j + (cutZ i.succ+cutZ i.castSucc)*meshScale
def weightZ (i : Fin 13) (j : Fin 48) :=
  rawSource (pointNum i j) pointDen * lengthZ i * weightW j / pointDen

theorem raw_source (x d : ℤ) (hd : 0 < d) : source430 (x/(d:ℝ)) = rawSource x d := by
  have hh : sf430 (-((x/(d:ℝ))^2/50)/1024) =
      -(x^2)*(d430:ℤ)/(50*d^2*1024) := by
    rw [sf430,← Reference.Rule.floor_divided (show 0 < 50*d^2*1024 by positivity)]
    congr 1
    push_cast
    have hp : 0 < (d:ℝ) := by exact_mod_cast hd
    (simp only [div_pow,mul_pow]; field_simp)
  rw [source430,normalizer430_eq,rawSource,expa430,hh,rawExp]

theorem edge_eq (k : Fin 14) : source430 (phaseCut pinned k) = rightEdge k := by
  rw [switch_zero,cutRef,rightEdge,← raw_source _ _ (by decide +kernel),Int.cast_natCast]

theorem den_pos : 0 < pointDen := by decide +kernel

theorem site_eq (i : Fin 13) (j : Fin 48) :
    nodePoint pinned i j = (pointNum i j:ℝ)/pointDen := by
  have ha : 0 < (arcScale:ℝ) := by norm_num [arcScale]
  have hm : 0 < (meshScale:ℝ) := by norm_num [meshScale]
  simp only [nodePoint,pointW,spanW,ruleNode,switch_zero,cutRef,pointNum,pointDen,lengthZ]
  push_cast
  field_simp

theorem weight_eq (i : Fin 13) (j : Fin 48) :
    weight430 pinned i j = weightZ i j := by
  rw [weight430,weightZ,site_eq,raw_source _ _ den_pos,
    ← Reference.Rule.floor_divided den_pos]
  congr 1
  have ha : 0 < (arcScale:ℝ) := by norm_num [arcScale]
  have hm : 0 < (meshScale:ℝ) := by norm_num [meshScale]
  simp only [phaseLength,ruleCoeff,switch_zero,cutRef,lengthZ]
  rw [show (pointDen:ℝ) = 2*(arcScale:ℝ)*meshScale by simp [pointDen]]
  push_cast
  field_simp
  skip

end Wits.Gaussian.V14.Phase
