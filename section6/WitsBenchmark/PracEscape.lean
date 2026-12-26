/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracLimit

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

open Trace

theorem cube_bounds (hr : f a < 0.16) (hn : 0 ≤ f u)
    (hx : x ∈ Icc (a+1.5) (a+4.2)) (hu : 3.2 < u-a) (ho : Opt 0.04 f x u) :
    (u-x)^2 ≤ (x-a)^2+4 ∧ u-x ∈ Icc (-3:ℝ) 5 ∧ u-a < 9 ∧ f u ∈ Icc (0:ℝ) 0.96 := by
  have h := ho a
  unfold row at h
  have h1 : (u-x)^2 ≤ (x-a)^2+4 := by linarith
  have h2 : (x-a)^2 ≤ 4.2^2 := by
    apply pow_le_pow_left₀ <;> linarith [hx.1,hx.2]
  have h3 : u-x < 4.8 := by nlinarith
  exact ⟨h1,⟨by linarith [hx.2],by linarith⟩,by linarith [hx.2],hn,
    by linarith [sq_nonneg (u-x)]⟩

def Outgoing (f : ℝ → ℝ) (a r u : ℝ) :=
  3.2 < u-a ∧ Opt 0.04 f r u ∧ (u-r)^2 ≤ (r-a)^2+4 ∧
  u-r ∈ Icc (-3:ℝ) 5 ∧ u-a < 9 ∧ f u ∈ Icc (0:ℝ) 0.96

def OutCut (f T : ℝ → ℝ) (a r : ℝ) :=
    r ∈ Icc (a+1.5) (a+4.2) ∧
    (∀ x ∈ Ico a r, OneSide f a x) ∧
    (∀ y ∈ Ioc r (a+4.2), ∀ v, Opt 0.04 f y v → 3.2 < v-a) ∧
    leftSignal T r ∈ basin f a ∧ Opt 0.04 f r (leftSignal T r) ∧
    0 ≤ leftSignal T r-a ∧ leftSignal T r-a ≤ gamma (r-a) ∧ leftSignal T r-a ≤ 0.72 ∧
    (∀ v, Opt 0.04 f r v → v = leftSignal T r ∨ Outgoing f a r v) ∧
    (r < a+4.2 → Outgoing f a r (T r))

theorem ray_cut (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (ht : ∀ x, Opt 0.04 (R h) x (T x)) (hrt : ∀ x, Tendsto T (𝓝[>] x) (𝓝 (T x))) :
    ∃ r, OutCut (R h) T a r := by
  obtain ⟨r,hx,u,hu,ho,hi,he⟩ := final_inside hc hm hb hg ha hr
  have hf := forced hc hm hb hg
  have h0 : r ∈ Icc a (a+4.2) := ⟨by linarith [hx.1],hx.2⟩
  have h1 := trace_before hf ht (by linarith [hx.1]) ho hu ha (wins hc hm hb hg ha hr)
  have h2 := ray_min hc hm hb hg ha hr h0 ho
  have h3 : u-a ≤ 3.2 := by
    linarith only [(hf.radius ha hu).trans reach_bounds.2,le_abs_self (u-a)]
  have h4 := (h2.2.2.2 h3).2
  have hh (v : ℝ) (hv : Opt 0.04 (R h) r v) : v=u ∨ Outgoing (R h) a r v := by
    rcases le_or_gt (v-a) 3.2 with hm'|hm'
    · have hh' := ((ray_min hc hm hb hg ha hr h0 hv).2.2.2 hm').1
      exact Or.inl (unique_branch hf hh' hu hv ho)
    exact Or.inr ⟨hm',hv,cube_bounds hr (R_nn h v) hx hm' hv⟩
  refine ⟨r,?_⟩
  unfold OutCut
  rw [h1]
  refine ⟨hx,hi,he,hu,ho,sub_nonneg.mpr h2.1,h4.1,h4.2,hh,?_⟩
  intro h5
  have ht' : 3.2 ≤ T r-a := by
    apply ge_of_tendsto ((hrt r).sub_const a)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h5)] with y hy hy'
    exact (he y ⟨hy,le_of_lt hy'⟩ _ (ht y)).le
  exact (hh _ (ht r)).resolve_left (by intro h;rw [h] at ht';linarith only [ht',h4.2])

end Wits.Gaussian.Local.Low
