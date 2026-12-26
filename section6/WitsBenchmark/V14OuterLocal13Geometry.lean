/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterArc_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow

namespace Local13

def constant (i : Fin 13) := (cells i).headD []
def location (i : Fin 14) := curve (cuts i)
def value (i : Fin 13) := curve (constant i)

theorem nominal_width {t : ℝ} (ht : |t| ≤ 0.75) (i : Fin 13) :
    6.58 < location i.succ t - location i.castSucc t := by
  have hc : ∀ (i : Fin 13), lower phaseB 7500 65800 (minus (cuts i.succ) (cuts i.castSucc)) = true := by
    decide +kernel
  refine lt_of_eq_of_lt ?_ (lower13 ht (hc i))
  norm_num

theorem nominal_gap {t : ℝ} (ht : |t| ≤ 0.75) (i : Fin 12) :
    6.53 < value i.succ t - value i.castSucc t := by
  have hc : ∀ i : Fin 12, lower phaseB 7500 65300
      (minus (constant i.succ) (constant i.castSucc)) = true := by decide +kernel
  refine lt_of_eq_of_lt ?_ (lower13 ht (hc i))
  norm_num

theorem outer_cuts {t : ℝ} (ht : |t| ≤ 0.75) :
    (-32.1195 < location 2 t ∧ location 2 t < -31.824) ∧
    (31.824 < location 11 t ∧ location 11 t < 32.1195) := by
  have h0 := lower13 (C:=[]) (D:=(cuts 2)) (m:=318240) ht (by decide +kernel)
  have h1 := lower13 (C:=(cuts 2)) (D:=[]) (m:=-321195) ht (by decide +kernel)
  have h2 := lower13 (C:=(cuts 11)) (D:=[]) (m:=318240) ht (by decide +kernel)
  have h3 := lower13 (C:=[]) (D:=(cuts 11)) (m:=-321195) ht (by decide +kernel)
  change (-32.1195 < location 2 t ∧ location 2 t < -31.824) ∧
    (31.824 < location 11 t ∧ location 11 t < 32.1195)
  unfold location
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

theorem last_cuts {t : ℝ} (ht : |t| ≤ 0.75) :
    (-40.531 < location 1 t ∧ location 1 t < -40.212) ∧
    (40.212 < location 12 t ∧ location 12 t < 40.531) := by
  have h0 := lower13 (C:=[]) (D:=(cuts 1)) (m:=402120) ht (by decide +kernel)
  have h1 := lower13 (C:=(cuts 1)) (D:=[]) (m:=-405310) ht (by decide +kernel)
  have h2 := lower13 (C:=(cuts 12)) (D:=[]) (m:=402120) ht (by decide +kernel)
  have h3 := lower13 (C:=[]) (D:=(cuts 12)) (m:=-405310) ht (by decide +kernel)
  change (-40.531 < location 1 t ∧ location 1 t < -40.212) ∧
    (40.212 < location 12 t ∧ location 12 t < 40.531)
  unfold location
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

theorem outer_gaps {t : ℝ} (ht : |t| ≤ 0.75) :
    (8.65 < value 1 t - value 0 t ∧ 8.65 < value 12 t - value 11 t) ∧
    (8.07 < value 2 t - value 1 t ∧ 8.07 < value 11 t - value 10 t) := by
  have h0 := lower13 (C:=(constant 1)) (D:=(constant 0)) (m:=86500) ht (by decide +kernel)
  have h1 := lower13 (C:=(constant 12)) (D:=(constant 11)) (m:=86500) ht (by decide +kernel)
  have h2 := lower13 (C:=(constant 2)) (D:=(constant 1)) (m:=80700) ht (by decide +kernel)
  have h3 := lower13 (C:=(constant 11)) (D:=(constant 10)) (m:=80700) ht (by decide +kernel)
  change (8.65 < value 1 t - value 0 t ∧ 8.65 < value 12 t - value 11 t) ∧
    (8.07 < value 2 t - value 1 t ∧ 8.07 < value 11 t - value 10 t)
  unfold value
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

theorem end_values {t : ℝ} (ht : |t| ≤ 0.75) :
    (value 0 t < -44.56 ∧ 44.56 < value 12 t) ∧
    (value 0 t < location 1 t ∧ location 12 t < value 12 t) := by
  have h0 := lower13 (C:=[]) (D:=(constant 0)) (m:=445600) ht (by decide +kernel)
  have h1 := lower13 (C:=(constant 12)) (D:=[]) (m:=445600) ht (by decide +kernel)
  have h2 := lower13 (C:=(cuts 1)) (D:=(constant 0)) (m:=0) ht (by decide +kernel)
  have h3 := lower13 (C:=(constant 12)) (D:=(cuts 12)) (m:=0) ht (by decide +kernel)
  change (value 0 t < -44.56 ∧ 44.56 < value 12 t) ∧
    (value 0 t < location 1 t ∧ location 12 t < value 12 t)
  unfold location value
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

end Local13

end Wits.Gaussian.V14.Outer
