/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingEntryGrid

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

variable {q i j : ℝ}

theorem minimum_test (h : EntryPoint a q D V) (c : EntryGrid a q D V i j α k)
    (hw : 0 ≤ w) (hu : w ≤ reach) (hd : d ∈ Icc 0 w)
    (hs : (0.35-V)*freq*sin (freq*w) ≤ 0.08*D*cos (freq*w)) :
    (0.35-k/100-0.01)*freq*sin (freq*d) ≤ 0.08*((α+1)/40)*cos (freq*d) := by
  have h₁ := mul_nonneg freq_pos.le hd.1
  have h₂ := mul_le_mul_of_nonneg_left hd.2 freq_pos.le
  have h₃ := (mul_le_mul_of_nonneg_left hu freq_pos.le).trans reach_eq.le
  have h₄ := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [h₁,Real.pi_pos] : -(Real.pi/2) ≤ freq*d) h₃ h₂
  have h₅ := cos_monotone hd.1 (by linarith only [hu,reach_bounds.2]) hd.2
  have h₆ := Real.sin_nonneg_of_nonneg_of_le_pi h₁
    (by linarith only [h₂,h₃,Real.pi_pos])
  have h₇ := reach_cos hw hu
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right ?_ freq_pos.le) h₄ h₆
    (mul_nonneg (by linarith only [h.risk.2]) freq_pos.le)) (hs.trans ?_)
  · linarith only [c.V_mem.2]
  · exact mul_le_mul (by linarith only [c.D_mem.2]) h₅ h₇
      (by linarith only [c.D_index.1])

def lowRisk (k α : ℝ) :=
  0.35-Real.sqrt ((0.35-k/100)^2+(0.08*((α+1)/40)/freq)^2)

theorem minimum_risk (h : EntryPoint a q D V) (c : EntryGrid a q D V i j α k)
    (hx : 0.35-Real.sqrt ((0.35-V)^2+(0.08*D/freq)^2) ≤ x) : lowRisk k α ≤ x := by
  refine le_trans (sub_le_sub_left (Real.sqrt_le_sqrt (add_le_add ?_ ?_)) _) hx
  · apply pow_le_pow_left₀ <;> linarith only [h.risk.2,c.V_mem.1]
  · apply pow_le_pow_left₀
    · exact div_nonneg (mul_nonneg (by norm_num) h.pos.le) freq_pos.le
    · exact div_le_div_of_nonneg_right (by linarith only [c.D_mem.2]) freq_pos.le

def space (i : ℝ) :=
  if i < 12 then (6.134:ℝ) else if i < 25 then 5.8 else if i < 40 then 5.6 else 4.6

def minWidth (i j α : ℝ) := max 0 (space i-(j+α+2)/40)

def limit (i j α : ℝ) := 4+(i+1)/10+(j+α+2)/40+0.972

theorem entry_width (c : EntryGrid a q D V i j α k)
    (hw : 0 ≤ w) (ht : w ≤ reach) (hg : space i ≤ q+D+w) :
    minWidth i j α ∈ Icc 0 w ∧ minWidth i j α < 0.972 ∧ a+q+D+w < limit i j α := by
  have hu : minWidth i j α ≤ w := max_le hw (by linarith only [c.q_mem.2,c.D_mem.2,hg])
  refine ⟨⟨le_max_left _ _,hu⟩,hu.trans_lt (ht.trans_lt reach_bounds.2),?_⟩
  unfold limit
  linarith only [c.a_mem.2,c.q_mem.2,c.D_mem.2,ht,reach_bounds.2]

end Wits.Gaussian.V14.Saving
