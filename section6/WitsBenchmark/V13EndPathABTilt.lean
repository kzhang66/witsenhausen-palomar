/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAAObserved

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Complex (I)
variable {ι : Type} [Fintype ι] {m U : ι → ℝ}
variable {x t y u w a b c l r : ℝ} {z : ℂ}

structure StripData (m U : ι → ℝ) : Prop where
  positive : ∀ j, 0 < m j
  total : ∑ j, m j ≤ 5
  limits : ∀ j, |U j| ≤ 45
  witness : ∀ x : ℝ, |x| ≤ 44 → ∃ j, Real.exp (-80) < m j*gauss (x-U j)

def rWeight (m U : ι → ℝ) (x : ℝ) (j : ι) := m j*gauss (x-U j)
def rDensity (m U : ι → ℝ) (x : ℝ) := ∑ j, rWeight m U x j
def nearPart (m U : ι → ℝ) (a x : ℝ) (j : ι) :=
  if |U j-a| ≤ 16 then rWeight m U x j else 0
def farPart (m U : ι → ℝ) (a x : ℝ) (j : ι) :=
  if |U j-a| ≤ 16 then 0 else rWeight m U x j
def farTotal (m U : ι → ℝ) (a x : ℝ) := ∑ j, farPart m U a x j
def clipped44 (x : ℝ) := max (-44) (min 44 x)

theorem clip_bounds (x : ℝ) : |clipped44 x| ≤ 44 := by
  unfold clipped44
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_order (x : ℝ) (hu : |u| ≤ 45) (hf : ¬ |u-clipped44 x| ≤ 16)
    (hn : |w-clipped44 x| ≤ 16) :
    (x-clipped44 x)*(u-w) ≤ 0 := by
  have ho := lt_abs.mp (lt_of_not_ge hf)
  obtain ⟨hl,hr⟩ := abs_le.mp hn
  obtain ⟨h1,h2⟩ := abs_le.mp hu
  rcases le_or_gt x (-44) with h|h
  · have he : clipped44 x = -44 := max_eq_left ((min_le_right _ _).trans h)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [he,h])
      (by rcases ho with h'|h' <;> linarith only [h1,hr,he,h'])
  rcases le_or_gt x 44 with h'|h'
  · rw [show clipped44 x=x by rw [clipped44,min_eq_right h',max_eq_right h.le],sub_self,zero_mul]
  have he : clipped44 x = 44 := by rw [clipped44,min_eq_left h'.le,max_eq_right (by norm_num)]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [he,h'])
    (by rcases ho with h''|h'' <;> linarith only [h2,hl,he,h''])

theorem gaussian_tilt (h : (x-a)*(u-w) ≤ 0) :
    gauss (x-u)*gauss (a-w) ≤ gauss (a-u)*gauss (x-w) := by
  unfold gauss
  rw [mul_mul_mul_comm, mul_mul_mul_comm unitFactor (Real.exp (-((a-u)^2/2))),
    ←Real.exp_add,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h]))
    (mul_nonneg norm_pos.le norm_pos.le)

theorem weight_pos (h : StripData m U) (x : ℝ) (j : ι) :
    0 < rWeight m U x j := mul_pos (h.positive j) (bell_positive _)

end Wits.Gaussian.V13.FixedPath
