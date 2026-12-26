/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracEvery
public import WitsBenchmark.PracCurved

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

theorem occupied (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (hx : |x-a| ≤ 1.5) (ho : Opt 0.04 (R h) x u) : u ∈ basin (R h) a := by
  have hf := forced hc hm hb hg
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hx'
  have hh : row 0.04 (R h) x u < 0.25 := by
    refine lt_of_le_of_lt (ho a) ?_
    unfold row
    linarith only [hx',hr]
  have hu : R h u < 0.35 := by
    unfold row at hh
    linarith only [hh,sq_nonneg (u-x)]
  obtain ⟨b,hb',hv⟩ := hf.owner hu
  by_cases he : b=a
  · rwa [he] at hv
  have ht := abs_sub_le b x a
  rw [abs_sub_comm b x] at ht
  have hs := separation hc hm hb hg ha hb' he
  rcases lt_or_ge (R h b) 0.16 with hn|hn
  · have h1 : 3.1 < |x-b| := by linarith only [hs.2.2 hr hn,hx,ht]
    have h2 := pow_le_pow_left₀ (by norm_num) h1.le 2
    rw [sq_abs] at h2
    linarith only [hh,h2,coarse_row hf hb' hv x]
  have h1 : 2.5 < |x-b| := by linarith only [hs.2.1 hr,hx,ht]
  have h2 := pow_le_pow_left₀ (by norm_num) h1.le 2
  rw [sq_abs] at h2
  linarith only [hh,h2,coarse_D hf hb' hv hn x]

theorem ray_min (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (hx : x ∈ Icc a (a+4.2)) (ho : Opt 0.04 (R h) x u) :
    a ≤ u ∧ R h u ≤ 0.16+0.04*(u-a)*(8.4-(u-a)) ∧
    deriv (R h) u = 0.08*((x-a)-(u-a)) ∧
    (u-a ≤ 3.2 → u ∈ basin (R h) a ∧ u-a ≤ gamma (x-a) ∧ u-a ≤ 0.72) := by
  have hf := forced hc hm hb hg
  have hl : a ≤ u := by
    rcases hx.1.eq_or_lt with e|h1
    · subst x;exact (own_row hc hm hb hg ha hr ho).ge
    exact ordered (by norm_num) h1 (wins hc hm hb hg ha hr) ho
  have hu := sub_nonneg.mpr hl
  have h1 : R h u ≤ 0.16+0.04*(u-a)*(8.4-(u-a)) := by
    have ht := ho a
    unfold row at ht
    linarith only [ht,hr,mul_le_mul_of_nonneg_left hx.2 hu]
  have h2 : deriv (R h) u = 0.08*((x-a)-(u-a)) := by
    linarith only [Wits.stationary ho (hf.diff u).hasDerivAt]
  refine ⟨hl,h1,h2,fun hs => ?_⟩
  have hh : a+1*(u-a)=u := by ring
  have hv := (short_general hc hm hb hg ha hr (by norm_num : |(1:ℝ)|=1) hu hs
    (by rwa [hh]) (by rw [hh];intro _ _;linarith [hx.2])).1
  have ht := hf.gamma_bound ha hr (by norm_num : |(1:ℝ)|=1)
    (show x-a ∈ Icc (0:ℝ) 4.2 from ⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩)
    hu hv (by rw [hh,one_mul,h2])
  exact ⟨hh ▸ hv,ht⟩

end Wits.Gaussian.Local.Low
