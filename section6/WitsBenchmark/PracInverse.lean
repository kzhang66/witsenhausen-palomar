/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBridge_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

def disp (d : ℝ) := d+(0.19*freq/0.08)*sin (freq*d)

theorem disp_cont : Continuous disp := by unfold disp;fun_prop

theorem disp_diff (hd : d ∈ Icc (0:ℝ) 0.972) : 0.99 < deriv disp d := by
  have hh : -0.001 ≤ cos (freq*d) := by
    rcases le_total (freq*d) (π/2) with h1|h1
    · have ha : -(π/2) ≤ freq*d := by linarith [Real.pi_pos,mul_nonneg freq_pos.le hd.1]
      exact le_trans (by norm_num) (Real.cos_nonneg_of_mem_Icc ⟨ha,h1⟩)
    have h2 := Real.sin_le (sub_nonneg.mpr h1)
    rw [Real.sin_sub_pi_div_two] at h2
    linarith only [h2,mul_le_mul_of_nonneg_left hd.2 freq_pos.le,freq_limits.2,Real.pi_gt_d20]
  have he : HasDerivAt disp (1+(0.19/0.08)*freq^2*cos (freq*d)) d := by
    refine HasDerivAt.congr_deriv ((hasDerivAt_id' d).add ((((hasDerivAt_id' d).const_mul freq).sin).const_mul
      (0.19*freq/0.08))) ?_
    ring
  rw [he.deriv,freq_sq]
  linarith only [hh]

theorem disp_mono : StrictMonoOn disp (Icc 0 0.972) := by
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _) disp_cont.continuousOn
    (fun _ hd => lt_trans (by norm_num) (disp_diff (interior_subset hd)))

theorem disp_end : 4.2 < disp 0.72 := by
  have h0 : 0 ≤ π/2-freq*0.72 := by linarith [freq_limits.2,Real.pi_gt_d20]
  have h1 : π/2-freq*0.72 ≤ 0.41 := by linarith [freq_limits.1,Real.pi_lt_d20]
  have h2 := Real.one_sub_sq_div_two_le_cos (x := π/2-freq*0.72)
  rw [Real.cos_pi_div_two_sub] at h2
  have h3 : 0.915 < sin (freq*0.72) := by
    linarith only [h2,pow_le_pow_left₀ h0 h1 2]
  unfold disp
  have h4 := mul_le_mul freq_limits.1.le h3.le (by norm_num) freq_pos.le
  norm_num
  linarith only [h4]

theorem gamma_unique (hs : s ∈ Icc (0:ℝ) 4.2) :
    ∃! d, d ∈ Icc (0:ℝ) 0.72 ∧ disp d=s := by
  have h0 : disp 0 = 0 := by simp [disp]
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 0.72)
    disp_cont.continuousOn (show s ∈ Icc (disp 0) (disp 0.72) by
      rw [h0];exact ⟨hs.1,hs.2.trans disp_end.le⟩)
  exact ⟨d,⟨hd,he⟩,fun y hy => disp_mono.injOn ⟨hy.1.1,by linarith [hy.1.2]⟩
    ⟨hd.1,by linarith [hd.2]⟩ (hy.2.trans he.symm)⟩

def gamma (s : ℝ) := if hs : s ∈ Icc (0:ℝ) 4.2 then (gamma_unique hs).exists.choose else 0

theorem gamma_spec (hs : s ∈ Icc (0:ℝ) 4.2) :
    gamma s ∈ Icc (0:ℝ) 0.72 ∧ disp (gamma s)=s := by
  rw [gamma,dif_pos hs]
  exact (gamma_unique hs).exists.choose_spec

end Wits.Gaussian.Local.Low
