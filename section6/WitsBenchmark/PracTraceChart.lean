/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTraceRect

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

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

open Dual

def NearChart (f : ℝ → ℝ) (a L x u : ℝ) :=
  ∃ F : ℝ → ℝ, AnalyticAt ℝ F (a+x) ∧ F (a+x) = u ∧
    0 < deriv F (a+x) ∧ deriv F (a+x) < 0.57 ∧
    ∀ᶠ y in 𝓝 (a+x), y-a ∈ Icc 0 L → ∀ v, Opt 0.04 f y v → v-a < 0.90 → F y=v

theorem chart_inverse {F : ℝ → ℝ} (ha : AnalyticAt ℝ F u) (hn : 0 < deriv F u)
    (he : F u=x) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G x ∧ G x=u ∧ deriv G x = (deriv F u)⁻¹ ∧
    ∀ᶠ y in 𝓝 x, F (G y)=y := by
  subst x
  have h := (ha.contDiffAt (n := 1)).hasStrictDerivAt_deriv one_ne_zero
  have hd := h.hasStrictFDerivAt_equiv hn.ne'
  let p := hd.toOpenPartialHomeomorph F
  have hx : u ∈ p.source := hd.mem_toOpenPartialHomeomorph_source
  have hy : F u ∈ p.target := p.map_source hx
  have hp : AnalyticAt ℝ p.symm (F u) := p.analyticAt_symm' hx ha hd.hasFDerivAt.fderiv
  have he : p.symm (F u) = u := p.left_inv hx
  have hr : ∀ᶠ y in 𝓝 (F u), F (p.symm y) = y :=
    by filter_upwards [p.open_target.mem_nhds hy] with y hy' using p.right_inv hy'
  have hv : HasDerivAt F (deriv F u) (p.symm (F u)) := by rw [he];exact h.hasDerivAt
  exact ⟨p.symm,hp,he,(hv.of_local_left_inverse hp.continuousAt hn.ne' hr).deriv,hr⟩

theorem root_inverse : RootAt f a x d ↔ inverseState 0.04 f (a+d) = a+x := by
  unfold RootAt inverseState
  norm_num
  constructor <;> intro h <;> linarith only [h]

theorem near_chart_pos (hf : Forced f) (hA : ∀ w, AnalyticAt ℝ f w) (ha : Center f a)
    (hs : RisingTest f a L) (hx : x ∈ Ioc (0:ℝ) L)
    (hu : u-a ∈ Ico (0:ℝ) 0.90) (ho : Opt 0.04 f (a+x) u)
    (hcoord : ∀ y ∈ Icc 0 L, ∀ v, Opt 0.04 f (a+y) v → 0 ≤ v-a) :
    NearChart f a L x u := by
  have hr : RootAt f a x (u-a) := root_opt hf (by rwa [add_sub_cancel])
  have h0 := hs x ⟨hx.1.le,hx.2⟩ _ hu hr
  rw [add_sub_cancel] at h0
  have h1 : 0 < u-a := hu.1.lt_of_ne (by
    intro he
    unfold RootAt at hr
    rw [← he,add_zero,ha.2] at hr
    linarith only [hr,hx.1])
  have hd : HasDerivAt (inverseState 0.04 f) (1+(2*0.04)⁻¹*deriv (deriv f) u) u :=
    (hasDerivAt_id' u).add (((hf.diff₂ u).hasDerivAt).const_mul _)
  have h2 : 1.79 ≤ deriv (inverseState 0.04 f) u := by
    rw [hd.deriv]
    norm_num
    linarith only [h0]
  have h3 : 0 < deriv (inverseState 0.04 f) u := by linarith
  obtain ⟨G,hg,he,hm,hg'⟩ := chart_inverse (analytic_state _ hA _) h3 (inverse_state (by norm_num) hA ho)
  refine ⟨G,hg,he,by rw [hm];positivity,?_,?_⟩
  · rw [hm,inv_eq_one_div,div_lt_iff₀ h3]
    linarith only [h2]
  have hn := hg.continuousAt.sub (continuousAt_const (y:=a))
  have hh : ∀ᶠ y in 𝓝 (a+x), G y-a ∈ Ioo 0 0.90 :=
    hn (isOpen_Ioo.mem_nhds (by simpa [he] using (show u-a ∈ Ioo 0 0.90 from ⟨h1,hu.2⟩)))
  filter_upwards [hg',hh] with y hy hy'
  intro hxy v hv hv'
  have hv0 : Opt 0.04 f (a+(y-a)) v := by rwa [add_sub_cancel]
  have ht : RootAt f a (y-a) (G y-a) := root_inverse.mpr (by rwa [add_sub_cancel,add_sub_cancel])
  have ht' : RootAt f a (y-a) (v-a) := root_opt hf (by rwa [add_sub_cancel a v])
  have h4 := stationary_unique hf hs hxy ⟨hy'.1.le,hy'.2⟩ ⟨hcoord _ hxy v hv0,hv'⟩ ht ht'
  linarith only [h4]

end Wits.Gaussian.Local.Low
