/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACSector

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

structure phasePair (c Z : ℂ) : Prop where
  pos : 0 < c.re
  cone : coherent c
  mean : ‖Z‖ ≤ 55*c.re

theorem phasePair.ne (h : phasePair c Z) : c ≠ 0 := by
  have hp := h.pos
  intro hz
  rw [hz,Complex.zero_re] at hp
  exact lt_irrefl _ hp

theorem phasePair.ratio (h : phasePair c Z) : ‖Z/c‖ < 57 := by
  have hp := norm_pos_iff.mpr h.ne
  rw [norm_div,div_lt_iff₀ hp]
  linarith only [hp,h.mean,Complex.re_le_norm c]

theorem phasePair.scale (h : phasePair c Z) (ha : 0 < a) : phasePair (a*c) (a*Z) := by
  refine ⟨?_,coherent_mul ha.le h.cone,?_⟩
  · rw [Complex.re_ofReal_mul]
    exact mul_pos ha h.pos
  rw [norm_mul,Complex.norm_of_nonneg ha.le,Complex.re_ofReal_mul,mul_left_comm (55:ℝ)]
  exact mul_le_mul_of_nonneg_left h.mean ha.le

theorem phasePair.sum {ι : Type} [Fintype ι] [Nonempty ι] {g f : ι → ℂ}
    (h : ∀ i, phasePair (g i) (f i)) : phasePair (∑ i, g i) (∑ i, f i) := by
  refine ⟨?_,?_,?_⟩
  · rw [Complex.re_sum]
    exact Finset.sum_pos (fun i _ => (h i).pos) Finset.univ_nonempty
  · rw [coherent,Complex.re_sum]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ)≤0.8205)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).cone
  rw [Complex.re_sum,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (h i).mean)

theorem phase_weight_ne (ht : phaseOk τ) (i : Fin 13) (y x : ℝ) :
    phaseKernel i τ y x ≠ 0 := by
  have he : diskLength i τ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le
    (by norm_num) (length_disk_bound ht i).1)
  rw [phaseKernel_split]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by have := norm_pos;positivity))
    (mul_ne_zero he (Complex.exp_ne_zero _))

theorem phase_weight_pair (ht : phaseOk τ) (hx : |x| ≤ 1) (hy : |y| ≤ 60) (i : Fin 13) :
    phasePair (phaseKernel i τ y x) (phaseKernel i τ y x * signalDisk i τ x) := by
  have hh := phaseKernel_cone ht hx hy i
  have hp := norm_pos_iff.mpr (phase_weight_ne ht i y x)
  refine ⟨(mul_pos (by norm_num) hp).trans_le hh,hh,?_⟩
  rw [norm_mul]
  unfold coherent at hh
  linarith only [hh,hp,mul_le_mul_of_nonneg_left (phase_node_bounds ht hx i).2.2.1 hp.le]

end Wits.Gaussian.V13.FixedPath
