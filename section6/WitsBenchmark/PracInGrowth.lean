/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInMass

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem small_travel (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hd : 1.5 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.27) (hx : x ∈ Ioo r (r+0.1)) :
    T x-T r ∈ Icc (0:ℝ) 0.06 := by
  have hw : TravelSpec 0.27 3.55 3.32 2.96 := Or.inr ⟨rfl,rfl,rfl,rfl⟩
  have h := Rise.physical ht hk hw hv hd (e:=0)
    (by rw [sub_nonneg,le_min_iff];exact ⟨hd,by norm_num⟩)
    (by norm_num : (0:ℝ) < 3.55) (by norm_num) (L:=3.32) (J:=2.96) (by norm_num)
      (by norm_num) (sub_nonneg.mpr hx.1.le)
  rw [add_sub_cancel] at h
  refine ⟨h.1,?_⟩
  rcases h.2 with h|h|h
  · exact h.trans (max_le le_rfl (by rw [div_le_iff₀ (by norm_num)];linarith only [hx.2]))
  · linarith only [hx.2,h.1]
  linarith only [hx.2,h]

theorem likelihood_floor (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (0:ℝ) 72) (hd : 1.5 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.27) (z : ℝ) :
    exp (-109-(|z|+0.06)^2/2) ≤ Z (p.source.map T) (T r+z) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  let S := Ioo r (r+0.1)
  let c := exp (-((|z|+0.06)^2/2))
  have hi := (Zint (p.source.map T) (T r+z)).comp_measurable ht.1.sig
  have he : exp (-109-(|z|+0.06)^2/2) ≤ (∫ x, S.indicator (fun _ => c) x ∂p.source) := by
    rw [integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,sub_eq_add_neg,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (incoming_mass hp hr).le (Real.exp_pos _).le
  rw [Z,integral_map ht.1.sig.aemeasurable (Zint (p.source.map T) _).aestronglyMeasurable]
  apply he.trans (integral_mono ((integrable_const _).indicator measurableSet_Ioo) hi ?_)
  intro x
  change S.indicator (fun _ => c) x ≤ Gaussian.W (T r+z) (T x)
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    have hh := small_travel ht hk hd hv hx
    have hu : |T x-(T r+z)| ≤ |z|+0.06 :=
      abs_le.mpr ⟨by linarith only [hh.1,le_abs_self z],by linarith only [hh.2,neg_le_abs z]⟩
    have hq := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hq
    exact Real.exp_le_exp.mpr (by linarith only [hq])
  rw [indicator_of_notMem hx]
  exact (Wpos _ _).le

theorem posterior_growth (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (0:ℝ) 72) (hd : 1.5 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.27) (z : ℝ) :
    |p.fit T (T r+z)-T r| ≤ |z|+Real.sqrt ((|z|+0.06)^2+218) ∧
    |p.fit T (T r+z)-T r| ≤ 2*|z|+18 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  let μ := p.source.map T
  let y := T r+z
  have hl := Real.log_le_log (Real.exp_pos _) (likelihood_floor ht hp hk hr hd hv z)
  rw [Real.log_exp] at hl
  have h1 : (y-post μ y)^2 ≤ (|z|+0.06)^2+218 := by
    have hu : (y-post μ y)^2 ≤ loss μ y y / Z μ y := by
      rw [le_div_iff₀ (Zpos _ _),projection μ y y]
      exact le_add_of_nonneg_left (loss_nonneg ..)
    have he := hu.trans (jensen_posterior μ y)
    unfold μ y at he
    unfold μ y
    linarith only [hl,he]
  have h2 : |y-post μ y| ≤ Real.sqrt ((|z|+0.06)^2+218) :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs];exact h1)
  have h3 : Real.sqrt ((|z|+0.06)^2+218) ≤ |z|+18 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [abs_nonneg z]⟩
  change |post μ y-T r| ≤ _ ∧ |post μ y-T r| ≤ _
  have h4 : |post μ y-T r| ≤ |z|+Real.sqrt ((|z|+0.06)^2+218) := by
    rw [show post μ y-T r=z-(y-post μ y) by unfold y;ring]
    exact (abs_sub _ _).trans (add_le_add le_rfl h2)
  exact ⟨h4,by linarith only [h3,h4]⟩

end Wits.Gaussian.Local.Low.Incoming
