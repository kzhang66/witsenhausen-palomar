/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathEffort

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {L : (ℝ × ℝ → ℝ) → ℝ}

def raw (μ : Measure Ω) (U V : Ω → ℝ) (t y : ℝ) (F : ℝ × ℝ → ℝ) :=
  avg μ U V (fun p => F (y-atTime t p,p.2)*bell y t p)
def expect (μ : Measure Ω) (U V : Ω → ℝ) (t y : ℝ) (F : ℝ × ℝ → ℝ) :=
  raw μ U V t y F / mass μ U V t y

structure Law (L : (ℝ × ℝ → ℝ) → ℝ) : Prop where
  one : L (fun _ => 1) = 1
  add : ∀ F G, Continuous F → Continuous G →
    L (fun p => F p+G p) = L F + L G
  scale : ∀ c : ℝ, ∀ F : ℝ × ℝ → ℝ, L (fun p => c*F p) = c*L F

theorem raw_int (h : Data μ U V M) (a y : ℝ) {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Integrable (fun x => F (y-atTime a (position U V x),(position U V x).2)*bell y a (position U V x)) μ :=
  average_integrable h (F:=fun p => F (y-atTime a p,p.2)*bell y a p)
    (by unfold bell gauss atTime;fun_prop)

theorem law (h : Data μ U V M) (a y : ℝ) : Law (expect μ U V a y) := by
  constructor
  · have hh := mass_pos h a y
    unfold expect raw
    simp only [one_mul]
    exact div_self hh.ne'
  · intro F G hF hG
    simp only [expect,raw,avg,add_mul]
    rw [integral_add (raw_int h a y hF) (raw_int h a y hG),add_div]
  · intro r F
    simp only [expect,raw,avg,mul_assoc,integral_const_mul,mul_div_assoc]

theorem Law.const (h : Law L) (c : ℝ) : L (fun _ => c) = c := by
  simpa only [h.one,mul_one] using h.scale c (fun _ => 1)

theorem Law.sub (h : Law L) (F G : ℝ × ℝ → ℝ) (hf : Continuous F) (hg : Continuous G) :
    L (fun p => F p-G p) = L F-L G := by
  have he := h.add F (fun p => (-1)*G p) hf (continuous_const.mul hg)
  rw [h.scale] at he
  simpa only [neg_one_mul,sub_eq_add_neg] using he

def mon (i j : ℕ) (p : ℝ × ℝ) := p.1^i*p.2^j
def mom (L : (ℝ × ℝ → ℝ) → ℝ) (i j : ℕ) := L (mon i j)
def triple (L : (ℝ × ℝ → ℝ) → ℝ) (F : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ) :=
  L fun x => L fun y => L (F x y)

theorem mon_cont (i j : ℕ) : Continuous (mon i j) := by unfold mon;fun_prop

theorem mom_one (h : Law L) : mom L 0 0 = 1 := by
  rw [mom,show mon 0 0 = fun _ => 1 by funext p;simp [mon],h.one]

end Wits.Gaussian.V13.FixedPath
