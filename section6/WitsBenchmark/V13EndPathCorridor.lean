/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathColumns

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def separation (A : Fin 13 → ℝ) (i j : Fin 13) := min 14 (|A j-A i|-0.900001)

def allowed (A : Fin 13 → ℝ) (i : Fin 13) (u : ℝ) : Prop :=
  (i ≠ 0 → A i-0.45 ≤ u) ∧ (i ≠ 12 → u ≤ A i+0.45)

def blend (a u t : ℝ) := (1-a)*u+a*t

theorem continued {u e l q A : ℝ} (hu : |u-A| < 0.195) (he : |e| ≤ 0.065*|l|)
    (hl : |l| ≤ 0.002) (hq : |q| ≤ 0.0022) :
    |u+e+q-A| < 0.20 := by
  rw [abs_lt] at hu ⊢
  rw [abs_le] at hq
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]

theorem blend_abs {u t r s : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hu : |u-r| ≤ 0.20)
    (ht : |t-s| ≤ 0.33) : |blend a u t - blend a r s| ≤ 0.33 := by
  rw [show blend a u t - blend a r s = (1-a)*(u-r)+a*(t-s) by unfold blend;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (sub_nonneg.mpr ha.2)]
  nlinarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha.2),
    mul_le_mul_of_nonneg_left ht ha.1,ha.2]

theorem blend_allowed {A : Fin 13 → ℝ} {i : Fin 13} {u t : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hu : allowed A i u) (ht : allowed A i t) : allowed A i (blend a u t) := by
  unfold blend
  constructor
  · intro hi
    linarith [mul_le_mul_of_nonneg_left (hu.1 hi) (sub_nonneg.mpr ha.2),
      mul_le_mul_of_nonneg_left (ht.1 hi) ha.1]
  · intro hi
    linarith [mul_le_mul_of_nonneg_left (hu.2 hi) (sub_nonneg.mpr ha.2),
      mul_le_mul_of_nonneg_left (ht.2 hi) ha.1]

theorem ordered_signals {A E : Fin 13 → ℝ} (hE : ∀ i, |A i-E i| ≤ 0.0000005)
    (he : StrictMono E) {i j : Fin 13} (hij : i < j) {u v : ℝ} (hu : allowed A i u)
    (hv : allowed A j v) : separation E i j ≤ |v-u| := by
  have hi : i ≠ 12 := by omega
  have hj : j ≠ 0 := by omega
  refine (min_le_right _ _).trans ?_
  rw [abs_of_pos (sub_pos.mpr (he hij))]
  linarith [(abs_le.mp (hE i)).2,(abs_le.mp (hE j)).1,hu.2 hi,hv.1 hj,le_abs_self (v-u)]

theorem band_gap {A E : Fin 13 → ℝ} (hE : ∀ i, |A i-E i| ≤ 0.0000005)
    (he : StrictMono E) {i j : Fin 13} (hij : j ≠ i) {u v : ℝ} (hu : allowed A i u)
    (hv : allowed A j v) : separation E i j ≤ |v-u| := by
  rcases lt_or_gt_of_ne hij with hs|hs
  · have hh := ordered_signals hE he hs hv hu
    rwa [separation,abs_sub_comm (E i),abs_sub_comm u] at hh
  · exact ordered_signals hE he hs hu hv

end Wits.Gaussian.V13.FixedPath
