/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracStart
public import Wits.TraceCheck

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

variable {b t : ℝ}

theorem final_inside (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16) :
    ∃ r ∈ Icc (a+1.5) (a+4.2), ∃ u ∈ basin (R h) a, Opt 0.04 (R h) r u ∧
      (∀ x ∈ Ico a r, OneSide (R h) a x) ∧
      (∀ y ∈ Ioc r (a+4.2), ∀ v, Opt 0.04 (R h) y v → 3.2 < v-a) := by
  have hf := forced hc hm hb hg
  let S := sideRows (R h) a (a+4.2) a
  have hs : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (side_closed hf.diff.continuous a (a+4.2) a)
      (show S ⊆ Icc a (a+4.2) from fun _ hh => hh.1)
  have hex (x : ℝ) : ∃ u, Opt 0.04 (R h) x u := by
    obtain ⟨v,hv⟩ := last_exists (by norm_num : (0:ℝ)<0.04) hf.diff.continuous (R_nn h) x
    exact ⟨v,hv.1⟩
  have h0 : a+1.5 ∈ S := by
    obtain ⟨v,hv⟩ := hex (a+1.5)
    have hu := occupied hc hm hb hg ha hr (by rw [add_sub_cancel_left,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1.5)]) hv
    exact ⟨⟨by linarith,by linarith⟩,v,((hf.radius ha hu).trans reach_bounds.2).le,hv⟩
  obtain ⟨r,h1,h2⟩ := hs.exists_isMaxOn ⟨_,h0⟩ continuous_id.continuousOn
  obtain ⟨hx,u,hu,ho⟩ := h1
  have h3 := (abs_le.mp hu).2
  have h4 := ((ray_min hc hm hb hg ha hr hx ho).2.2.2 (by linarith)).1
  refine ⟨r,⟨h2 h0,hx.2⟩,u,h4,ho,?_,?_⟩
  · intro y hy
    apply one_of_all hf (hex _)
    intro v hv
    have hm' := ordered (by norm_num) hy.2 hv ho
    exact ((ray_min hc hm hb hg ha hr ⟨hy.1,hy.2.le.trans hx.2⟩ hv).2.2.2 (by linarith)).1
  intro y hy v hv
  apply lt_of_not_ge
  intro hv'
  have hy' : y ∈ Icc a (a+4.2) := ⟨hx.1.trans hy.1.le,hy.2⟩
  have h5 := ((ray_min hc hm hb hg ha hr hy' hv).2.2.2 hv').1
  exact (not_le.mpr hy.1) (h2 (show y ∈ S from ⟨hy',v,((hf.radius ha h5).trans reach_bounds.2).le,hv⟩))

theorem trace_before (hf : Forced f) (ht : ∀ x, Opt 0.04 f x (T x))
    (hr : a < r) (h1 : Opt 0.04 f r u) (h2 : u ∈ basin f a)
    (ha : Center f a) (hw : Opt 0.04 f a a) :
    Trace.leftSignal T r = u := by
  have hk : (0:ℝ)<0.04 := by norm_num
  have hm := mono_choice hk ht
  have h3 : Opt 0.04 f r (Trace.leftSignal T r) :=
    closed_choice hf.diff.continuous (tendsto_id.mono_left nhdsWithin_le_nhds)
      (hm.tendsto_nhdsLT r) (.of_forall ht)
  have h4 : Trace.leftSignal T r ≤ u := by
    apply csSup_le (nonempty_Iio.image T)
    rintro _ ⟨y,hy,rfl⟩
    exact ordered hk hy (ht _) h1
  have h0 : a ∈ basin f a := mem_connectedComponentIn ha.1
  have hu : Trace.leftSignal T r ∈ basin f a :=
    isPreconnected_connectedComponentIn.ordConnected.out h0 h2 ⟨ordered hk hr hw h3,h4⟩
  exact unique_branch hf hu h2 h3 h1

end Wits.Gaussian.Local.Low
