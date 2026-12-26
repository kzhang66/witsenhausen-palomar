/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAAMesh

@[expose] public section

set_option exponentiation.threshold 2000

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def rem7 (u : ℤ) := u*135-left135 u*(d430:ℤ)
def gap7 (u : ℤ) (r : Bool) := if r then (d430:ℤ)-rem7 u else rem7 u
def offset7 (u : ℤ) (r : Bool) := (gap7 u r:ℝ)/((d430:ℝ)*135)
def e7 (a : ℤ) := phaseSquare (phaseStage a 82) 10
def attenuation := e7 (-(d430:ℤ)/(135^2*1024))
def start7 (z : ℤ) := (c430:ℤ)*e7 (-(z^2)/(2*1024*135^2*(d430:ℤ)))/(d430:ℤ)
def ratio7 (z : ℤ) := e7 (-(2*z+(d430:ℤ))/(2*1024*135^2))

theorem offset_eq (u k : ℤ) :
    offset135 u k = offset7 u (decide (left135 u < k)) := by
  have hp := d430_pos
  simp only [offset135,offset7,gap7,rem7,val430,grid135]
  by_cases h : k ≤ left135 u
  · simp only [h,if_pos,not_lt.mpr h,decide_false,Bool.false_eq_true,if_false]
    push_cast
    field_simp
  · simp only [h,if_false,lt_of_not_ge h,decide_true,if_pos]
    push_cast
    field_simp
    ring

theorem offset_range (u : ℤ) (r : Bool) : offset7 u r ∈ Icc (0:ℝ) (1/135) := by
  cases r
  · simpa [offset_eq] using (phase_indices u (left135 u)).1
  · simpa [offset_eq] using (phase_indices u (left135 u + 1)).1

theorem attenuation_eq : expa430 (-(1/135^2)) = attenuation := by
  have he : sf430 (-(1/135^2)/1024) = -(d430:ℤ)/(135^2*1024) := by
    rw [sf430,← Reference.Rule.floor_divided (by decide : (0:ℤ) < 135^2*1024)]
    congr 1
    push_cast
    ring
  rw [expa430,he,attenuation,e7]

theorem start7_eq (u : ℤ) (r : Bool) : start430 (offset7 u r) = start7 (gap7 u r) := by
  have hd : (0:ℤ) < 2*1024*135^2*(d430:ℤ) := by decide +kernel
  have he : sf430 (-((offset7 u r)^2/2)/1024) =
      -((gap7 u r)^2)/(2*1024*135^2*(d430:ℤ)) := by
    rw [sf430,← Reference.Rule.floor_divided hd]
    congr 1
    have hp := d430_pos
    rw [offset7]
    push_cast
    field_simp
    ring
  rw [start430,normalizer430_eq,prod430,expa430,he,start7,e7]

theorem ratio7_eq (u : ℤ) (r : Bool) : ratio430 (offset7 u r) 0 = ratio7 (gap7 u r) := by
  have he : sf430 (ratioArg (offset7 u r)/1024) =
      -(2*gap7 u r+(d430:ℤ))/(2*1024*135^2) := by
    rw [sf430,← Reference.Rule.floor_divided (by decide : (0:ℤ) < 2*1024*135^2)]
    congr 1
    have hp := d430_pos
    rw [ratioArg,offset7]
    push_cast
    field_simp
    ring
  rw [ratio430,expa430,he,ratio7,e7]

end Wits.Gaussian.V14.Phase
