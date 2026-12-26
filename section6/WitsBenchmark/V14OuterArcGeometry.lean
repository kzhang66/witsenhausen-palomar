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

namespace Arc

def constant (i : Fin 12) := (cells i).headD []
def location (i : Fin 13) := curve (cuts i)
def value (i : Fin 12) := curve (constant i)

theorem nominal_width {t : ℝ} (ht : |t| ≤ phaseA.value) (i : Fin 10) :
    6.09 < location ⟨i.val+2,by omega⟩ t - location ⟨i.val+1,by omega⟩ t := by
  have hc : ∀ (i : Fin 10), lower phaseA 10454 60900 (minus (cuts ⟨i.val+2,by omega⟩) (cuts ⟨i.val+1,by omega⟩)) = true := by
    decide +kernel
  refine lt_of_eq_of_lt ?_ (lower12 ht (hc i))
  norm_num

theorem nominal_gap {t : ℝ} (ht : |t| ≤ phaseA.value) (i : Fin 11) :
    6.53 < value i.succ t - value i.castSucc t := by
  have hc : ∀ i : Fin 11, lower phaseA 10454 65300
      (minus (constant i.succ) (constant i.castSucc)) = true := by decide +kernel
  refine lt_of_eq_of_lt ?_ (lower12 ht (hc i))
  norm_num

theorem outer_cuts {t : ℝ} (ht : |t| ≤ phaseA.value) :
    (-34.07 < location 2 t ∧ location 2 t < -23.93) ∧
    (23.93 < location 10 t ∧ location 10 t < 34.07) := by
  have h0 := lower12 (C:=[]) (D:=(cuts 2)) (m:=239300) ht (by decide +kernel)
  have h1 := lower12 (C:=(cuts 2)) (D:=[]) (m:=-340700) ht (by decide +kernel)
  have h2 := lower12 (C:=(cuts 10)) (D:=[]) (m:=239300) ht (by decide +kernel)
  have h3 := lower12 (C:=[]) (D:=(cuts 10)) (m:=-340700) ht (by decide +kernel)
  change (-34.07 < location 2 t ∧ location 2 t < -23.93) ∧
    (23.93 < location 10 t ∧ location 10 t < 34.07)
  unfold location
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

theorem offsets {t : ℝ} (ht : |t| ≤ phaseA.value) :
    (3.738 < location 2 t - value 1 t ∧ location 2 t - value 1 t < 4.046) ∧
    (3.738 < value 10 t - location 10 t ∧ value 10 t - location 10 t < 4.046) := by
  have h0 := lower12 (C:=(cuts 2)) (D:=(constant 1)) (m:=37380) ht (by decide +kernel)
  have h1 := lower12 (C:=(constant 1)) (D:=(cuts 2)) (m:=-40460) ht (by decide +kernel)
  have h2 := lower12 (C:=(constant 10)) (D:=(cuts 10)) (m:=37380) ht (by decide +kernel)
  have h3 := lower12 (C:=(cuts 10)) (D:=(constant 10)) (m:=-40460) ht (by decide +kernel)
  change (3.738 < location 2 t - value 1 t ∧ location 2 t - value 1 t < 4.046) ∧
    (3.738 < value 10 t - location 10 t ∧ value 10 t - location 10 t < 4.046)
  unfold location value
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

theorem end_values {t : ℝ} (ht : |t| ≤ phaseA.value) :
    (10.39 < location 2 t - value 0 t ∧ 10.39 < value 11 t - location 10 t) ∧
    (8 < value 1 t - value 0 t ∧ 8 < value 11 t - value 10 t) := by
  have h0 := lower12 (C:=(cuts 2)) (D:=(constant 0)) (m:=103900) ht (by decide +kernel)
  have h1 := lower12 (C:=(constant 11)) (D:=(cuts 10)) (m:=103900) ht (by decide +kernel)
  have h2 := lower12 (C:=(constant 11)) (D:=(constant 10)) (m:=80000) ht (by decide +kernel)
  have h3 := lower12 (C:=(constant 1)) (D:=(constant 0)) (m:=80000) ht (by decide +kernel)
  change (10.39 < location 2 t - value 0 t ∧ 10.39 < value 11 t - location 10 t) ∧
    (8 < value 1 t - value 0 t ∧ 8 < value 11 t - value 10 t)
  unfold location value
  have hz : curve [] t = 0 := rfl
  norm_num only [hz,Int.cast_neg,Int.cast_ofNat] at h0 h1 h2 h3
  constructor <;> constructor <;> linarith

theorem abs_offsets {t : ℝ} (ht : |t| ≤ phaseA.value) :
    (3.738 < |value 1 t| - |location 2 t| ∧ |value 1 t| - |location 2 t| < 4.046) ∧
    (3.738 < |value 10 t| - |location 10 t| ∧ |value 10 t| - |location 10 t| < 4.046) := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := outer_cuts ht
  obtain ⟨⟨k₁,k₂⟩,⟨k₃,k₄⟩⟩ := offsets ht
  rw [abs_of_neg (by linarith : value 1 t < 0),abs_of_neg (by linarith : location 2 t < 0),
    abs_of_pos (by linarith : 0 < value 10 t),abs_of_pos (by linarith : 0 < location 10 t)]
  constructor <;> constructor <;> linarith

end Arc

end Wits.Gaussian.V14.Outer
