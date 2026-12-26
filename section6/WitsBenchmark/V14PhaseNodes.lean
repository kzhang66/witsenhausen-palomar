/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseGeometry

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def nodeD7 : ℤ := 2*scale7*meshScale
def nodeX7 (n : Fin 7) (i : Fin 13) (j : Fin 48) :=
  coord7 i (end7 n) (rootW j) meshScale
def source7 (n : Fin 7) (i : Fin 13) (j : Fin 48) :=
  rawSource (nodeX7 n i j) nodeD7
def mass7 (n : Fin 7) (i : Fin 13) (j : Fin 48) :=
  source7 n i j * span7 n i * weightW j / nodeD7
def nodeL7 (n : Fin 7) (i : Fin 13) (j : Fin 48) :=
  ellNum n i (rootW j) meshScale * (d430:ℤ) / ellDen n i meshScale
def nodeS7 (n : Fin 7) (i : Fin 13) (j : Fin 48) :=
  signal7 n i (rootW j) meshScale * (d430:ℤ) / cellD meshScale
def nodeA7 (n : Fin 7) (i : Fin 13) (j : Fin 48) :=
  nodeX7 n i j * (d430:ℤ) / nodeD7

theorem nodeD_pos : 0 < nodeD7 := by decide +kernel
theorem mesh_pos : 0 < meshScale := by decide +kernel

theorem scaled (x d : ℤ) (hd : 0 < d) :
    sf430 (x/(d:ℝ)) = x*(d430:ℤ)/d := by
  rw [sf430,div_mul_eq_mul_div,← Reference.Rule.floor_divided hd]
  push_cast
  rfl

theorem site7_eq (n : Fin 7) (i : Fin 13) (j : Fin 48) :
    nodePoint (τ7 n) i j = (nodeX7 n i j:ℝ)/nodeD7 := by
  rw [nodePoint,ruleNode,point_eq _ _ _ _ mesh_pos,nodeX7,nodeD7]
  push_cast
  rfl

theorem nodeA_eq (n : Fin 7) (i : Fin 13) (j : Fin 48) :
    sf430 (nodePoint (τ7 n) i j) = nodeA7 n i j := by
  rw [site7_eq,scaled _ _ nodeD_pos,nodeA7]

theorem nodeS_eq (n : Fin 7) (i : Fin 13) (j : Fin 48) :
    sf430 (nodeSignal (τ7 n) i j) = nodeS7 n i j := by
  rw [nodeSignal,nodePoint,phase_cell_value (within7 n),ruleNode,
    series_cast _ _ _ _ mesh_pos,scaled _ _ (by decide +kernel : 0 < cellD meshScale),nodeS7]

theorem nodeL_eq (n : Fin 7) (i : Fin 13) (j : Fin 48) :
    sf430 (nodeEll (τ7 n) i j) = nodeL7 n i j := by
  have hd : 0 < ellDen n i meshScale :=
    mul_pos (by decide +kernel) (span7_pos _ _)
  change sf430 (argE (τ7 n) i (ruleNode j)) = _
  rw [ruleNode,ell_cast _ _ _ _ mesh_pos,scaled _ _ hd,nodeL7]

theorem mass7_eq (n : Fin 7) (i : Fin 13) (j : Fin 48) :
    weight430 (τ7 n) i j = mass7 n i j := by
  rw [weight430,mass7,source7,site7_eq,raw_source _ _ nodeD_pos,
    ← Reference.Rule.floor_divided nodeD_pos]
  congr 1
  have ha : 0 < (scale7:ℝ) := by exact_mod_cast scale7_pos
  have hm : 0 < (meshScale:ℝ) := by exact_mod_cast mesh_pos
  rw [span_eq,ruleCoeff,show (nodeD7:ℝ) = 2*(scale7:ℝ)*meshScale by simp [nodeD7]]
  push_cast
  ring_nf

end Wits.Gaussian.V14.Phase
