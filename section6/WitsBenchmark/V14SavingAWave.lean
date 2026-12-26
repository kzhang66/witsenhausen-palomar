/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingASeries
public import WitsBenchmark.V14SavingFirstGrid

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

theorem local_wave {j a b : ℕ} (hj : j < 194) (h : waveOK j a b) :
    (a:ℝ)/10^15 ≤ 1-cos (freq*step j) ∧
    (b:ℝ)/10^15 ≤ step j-sin (freq*step j)/freq := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨ha,hb⟩
  · simp [step]
  have ha' : (a:ℝ)*10000+wave j 0 19+40 ≤ 10^19 := by exact_mod_cast ha
  have hb' : (b:ℝ)*1000000+(j:ℝ)*wave j 1 19+10000 ≤ (j:ℝ)*10^19 := by exact_mod_cast hb
  have hj' : (j:ℝ) ≤ 193 := by exact_mod_cast Nat.le_of_lt_succ hj
  have hx : step j ≤ 1.93 := by unfold step;linarith only [hj']
  have h₁ : 1 ≤ freq := by nlinarith only [freq_sq,freq_pos]
  have h₂ : freq ≤ 2 := by nlinarith only [freq_sq,freq_pos]
  have h₃ : 0 ≤ step j := by unfold step;positivity
  have hf := freq_pos
  have h₄ : |freq*step j| ≤ 4 := by rw [abs_of_nonneg (by positivity)];nlinarith
  have he := sine_poly h₄
  have hc := (abs_le.mp (wave_err j 0 19)).1
  have hs := (abs_le.mp (wave_err j 1 19)).1
  norm_num only [Nat.cast_ofNat] at hc hs
  constructor
  · linarith only [ha',hc,(abs_lt.mp he.2).2]
  have hh : sin (freq*step j)/freq ≤ step j * poly (freq*step j) 1 19 + 1/10^18 := by
    rw [div_le_iff₀ hf]
    linarith only [(abs_lt.mp he.1).2,h₁]
  have hj₀ : (0:ℝ) ≤ j := by positivity
  have hj₁ : (j:ℝ) = 100*step j := by unfold step;ring
  rw [hj₁] at hb' hj' hj₀
  linarith only [hh,hb',mul_le_mul_of_nonneg_left hs hj₀,hj']

theorem angle_grid {j a b d k m : ℕ} (hj : j < 194) (h : waveOK j a b) (hk : k ≤ 34)
    (hpay : m*10^9 ≤ 10*(34-k)*a+2*d*b+4000000000000*j*j) :
    (m:ℝ)/10^9 ≤ firstGrid (((k:ℝ)+1)/100) ((d:ℝ)/40) (step j) (step (j+1)) := by
  have hk' : (k:ℝ) ≤ 34 := by exact_mod_cast hk
  have hu : (m:ℝ)*10^9 ≤ 10*((34-k:ℕ):ℝ)*a+2*d*(b:ℝ)+4000000000000*j*(j:ℝ) := by
    exact_mod_cast hpay
  rw [Nat.cast_sub hk] at hu
  push_cast at hu
  obtain ⟨hc,hs⟩ := local_wave hj h
  have hc' := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hk')
  have hs' := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) d)
  rw [firstGrid,if_pos (by linarith only [hk'])]
  unfold step at *
  linarith only [hu,hc',hs']

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
