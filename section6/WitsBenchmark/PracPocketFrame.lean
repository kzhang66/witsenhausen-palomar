/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketCurvature

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

variable {S : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

def pressure (f : ℝ → ℝ) (a e z : ℝ) := e*deriv f (a+e*z)/2

structure Frame (μ : Measure ℝ) (S : Set ℝ) (a : ℝ) : Prop where
  cloud : Pattern μ S a
  interval : IsPreconnected S
  anchor : a ∈ S
  force : Forced (R (post μ))
  zero : deriv (R (post μ)) a = 0
  points : ∀ v ∈ S, |v-a| ≤ 0.52 ∧ 0.203 ≤ deriv (deriv (R (post μ))) v/2 ∧
    ∃ x, |x-a| ≤ 4.15 ∧ Opt 0.04 (R (post μ)) x v

structure Run (μ : Measure ℝ) (S : Set ℝ) (a e d : ℝ) : Prop where
  frame : Frame μ S a
  dir : |e|=1
  inside : ∀ z ∈ Icc (0:ℝ) d, a+e*z ∈ S
  start : pressure (R (post μ)) a e 0 = 0
  stop : pressure (R (post μ)) a e d ≤ 0.04*(4.15-d)

omit [IsProbabilityMeasure μ] in
theorem orient (hf : Frame μ S a) (hv : v ∈ S) :
    ∃ e, Run μ S a e |v-a| := by
  obtain ⟨_,_,x,hx,ho⟩ := hf.points v hv
  have hs := Wits.stationary ho (hf.force.diff _).hasDerivAt
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  rcases le_total a v with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine ⟨1,hf,abs_one,?_,by simp [pressure,hf.zero],?_⟩
    · exact fun z hz => hf.interval.ordConnected.out hf.anchor hv
        ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
    rw [pressure,one_mul,one_mul,show a+(v-a)=v by ring];linarith only [hr,hs]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  refine ⟨-1,hf,by norm_num,?_,by simp [pressure,hf.zero],?_⟩
  · exact fun z hz => hf.interval.ordConnected.out hv hf.anchor
      ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
  rw [pressure,show a+-1*(-(v-a))=v by ring];linarith only [hl,hs]

theorem pressure_deriv (hf : Forced F) (he : |e|=1) (a z : ℝ) :
    HasDerivAt (pressure F a e) (deriv (deriv F) (a+e*z)/2) z := by
  have he2 : e^2=1 := by rw [← sq_abs,he,one_pow]
  refine HasDerivAt.congr_deriv (((((hf.diff₂ _).hasDerivAt.comp z
    (((hasDerivAt_id' z).const_mul e).const_add a)).const_mul e).div_const 2)) (Eq.symm ?_)
  rw [mul_one];linear_combination -deriv (deriv F) (a+e*z)/2*he2

omit [IsProbabilityMeasure μ] in
theorem Run.gain (h : Run μ S a e d) (hlr : l < r)
    (hk : ∀ z ∈ Ioo l r, k ≤ deriv (deriv (R (post μ))) (a+e*z)/2) :
    k*(r-l) ≤ pressure (R (post μ)) a e r-pressure (R (post μ)) a e l := by
  have hd := pressure_deriv h.frame.force h.dir a
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope _ _ hlr
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have hh := hk z hz
  rw [hz',le_div_iff₀ (sub_pos.mpr hlr)] at hh
  exact hh

omit [IsProbabilityMeasure μ] in
theorem Run.basic (h : Run μ S a e d) (hl : 0 ≤ l) (hr : l < d) :
    0.203*(d-l) ≤ pressure (R (post μ)) a e d-pressure (R (post μ)) a e l :=
  h.gain hr (fun z hz => (h.frame.points _ (h.inside z ⟨hl.trans hz.1.le,hz.2.le⟩)).2.1)

theorem Run.improve (h : Run μ S a e d) (hw : Radius S a w)
    (hg : Estimate w t k) (hl : 0 ≤ l) (hr : r ≤ d) (hlr : l < r) (hu : r ≤ t) :
    k*(r-l) ≤ pressure (R (post μ)) a e r-pressure (R (post μ)) a e l := by
  apply h.gain hlr
  intro z hz
  have hz' := hl.trans hz.1.le
  refine sharpen h.frame.cloud hw hg (h.inside z ⟨hz',hz.2.le.trans hr⟩) ?_
  rw [add_sub_cancel_left,abs_mul,h.dir,one_mul,abs_of_nonneg hz']
  exact hz.2.le.trans hu

end Wits.Gaussian.Local.Scatter.Narrow
