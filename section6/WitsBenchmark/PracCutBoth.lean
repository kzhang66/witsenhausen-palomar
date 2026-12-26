/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCutDecrease_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

open Parameters Packet TableBound

def fullLeft (h : ℝ → ℝ) (a g : ℝ) :=
  transport (fun z => (a-h (a+z))^2) g 0

theorem full_cost (hg : 0 < g) (a t : ℝ) (h : ℝ → ℝ) :
    Charge.core g t 1 1 ≤ fullLeft h a g t+fromFull h a g t := by
  let H := h (a+g*t)
  have hh := costs (bell_plus (g*t)).le (bell_plus (g*(t-1))).le (a-H) (a+g-H)
  rw [show a+g-H-(a-H) = g by ring] at hh
  rw [fullLeft,fromFull,transport,transport,sub_zero,
    show a+g+g*(t-1)=a+g*t by ring,Charge.core,one_mul,one_mul]
  unfold H at hh
  linarith only [mul_le_mul_of_nonneg_left hh hg.le]

theorem risk_compare (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hg : 3.55 ≤ g) (hs : g ≤ s) (a : ℝ) :
    (∫ t in (-0.5:ℝ)..1.5, Charge.core s t 1 1) ≤ R h a+R h (a+g) := by
  have h0 : 0 < g := by linarith
  have hl : Integrable (fullLeft h a g) ∧ (∫ t, fullLeft h a g t) = R h a :=
    push h0 (R_integrable hc hb hh a) 0
  have hr := (parts hc hb hh h0 a).2.2
  have hi := hl.1.add hr.1
  have h2 (t : ℝ) : Charge.core s t 1 1 ≤ fullLeft h a g t+fromFull h a g t :=
    (less_far hg hs t).trans (full_cost h0 a t h)
  rw [← hl.2,← hr.2,← integral_add hl.1 hr.1,intervalIntegral.integral_of_le (by norm_num)]
  have he : 0 ≤ᶠ[ae volume] (fun t => fullLeft h a g t+fromFull h a g t) := by
    exact .of_forall fun t => (core_nonneg (h0.le.trans hs) zero_le_one zero_le_one t).trans (h2 t)
  exact le_trans (integral_mono ((continuous_core one_pos one_pos s).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self) hi.integrableOn h2) (setIntegral_le_integral hi he)

end Wits.Gaussian.Local.Cutoff
