/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTraceStartPrice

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

def SplitRows (f : ℝ → ℝ) (a L : ℝ) :=
  ∀ x ∈ Icc 0 L, ∀ u, Opt 0.04 f (a+x) u → u-a < 0.90 ∨ 2.55 < u-a

def FirstDeparture (f : ℝ → ℝ) (a L q : ℝ) :=
  q ∈ Ioc 1.21 L ∧
  (∃ u w, Opt 0.04 f (a+q) u ∧ Opt 0.04 f (a+q) w ∧ u-a < 0.90 ∧ 2.55 < w-a) ∧
  (∀ y ∈ Ico 0 q, ∀ v, Opt 0.04 f (a+y) v → v-a < 0.90) ∧
  (∀ y ∈ Ioc q L, ∀ v, Opt 0.04 f (a+y) v → 2.55 < v-a)

theorem cut_unique {q' : ℝ} (hq : FirstDeparture f a L q) (hq' : FirstDeparture f a L q') : q = q' := by
  obtain ⟨u,w,hu,hw,h1,h2⟩ := hq.2.1
  obtain ⟨v,z,hv,hz,h3,h4⟩ := hq'.2.1
  rcases lt_trichotomy q q' with he|he|he
  · linarith only [ordered (by norm_num : (0:ℝ)<0.04) (add_lt_add_right he a) hw hv,h2,h3]
  · exact he
  linarith only [ordered (by norm_num : (0:ℝ)<0.04) (add_lt_add_right he a) hz hu,h4,h1]

theorem first_exit (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ 0.22) (hl : 1.21 ≤ L) (hh : L ≤ 5.75)
    (hs : SplitRows (R (p.fit T)) a L) :
    let f := R (p.fit T)
    (∀ x ∈ Icc (0:ℝ) L, ∀ u, Opt 0.04 f (a+x) u → u-a < 0.90) ∨ ∃! q, FirstDeparture f a L q := by
  let f := R (p.fit T)
  have hf := actual ht
  have h1 : (0:ℝ) ≤ L := by linarith
  have cover : Icc 0 L ⊆ rowWindow f a L 0 0.90 ∪ rowWindow f a L 2.55 12 := by
    intro x hx
    obtain ⟨u,hu,_⟩ := last_exists (by norm_num : (0:ℝ)<0.04) hf.diff.continuous (R_nn _) (a+x)
    obtain ⟨hu1,hu2⟩ := near_coords ht ha hr (x:=x) ⟨hx.1,hx.2.trans hh⟩ hu
    rcases hs x hx u hu with h|h
    · exact Or.inl ⟨hx,u,⟨by linarith,by linarith⟩,hu⟩
    exact Or.inr ⟨hx,u,⟨by linarith,by linarith⟩,hu⟩
  by_cases h : ∀ x ∈ Icc (0:ℝ) L, ∀ u, Opt 0.04 f (a+x) u → u-a < 0.90
  · exact Or.inl h
  push_neg at h
  obtain ⟨x,hx,w,hw,hf'⟩ := h
  have hfar := (hs x hx w hw).resolve_left (not_lt.mpr hf')
  have hw' := (near_coords ht ha hr (x:=x) ⟨hx.1,hx.2.trans hh⟩ hw).2
  have h0 : 0 ∈ rowWindow f a L 0 0.90 :=
    ⟨left_mem_Icc.mpr h1,a,⟨by linarith,by linarith⟩,by rw [add_zero];exact basic_center ht ha⟩
  have h2 : x ∈ rowWindow f a L 2.55 12 :=
    ⟨hx,w,⟨by linarith,by linarith⟩,hw⟩
  obtain ⟨q,hq,⟨_,u,hu,hu'⟩,_,v,hv,hv'⟩ := isPreconnected_closed_iff.mp
    isPreconnected_Icc _ _ (window_closed hf.diff.continuous a L 0 0.90)
    (window_closed hf.diff.continuous a L 2.55 12) cover
    ⟨0,left_mem_Icc.mpr h1,h0⟩ ⟨x,hx,h2⟩
  have hu0 := (hs q hq u hu').resolve_right (by linarith only [hu.2])
  have hv0 := (hs q hq v hv').resolve_left (by linarith only [hv.1])
  have hq1 : 1.21 < q := by
    by_contra! hsmall
    have hsmall' := (start_analytic ht ha hr (x:=q) ⟨hq.1,hsmall⟩).2.2.2.2.2 v hv'
    linarith only [hsmall,hsmall'.2,hv0]
  have hcut : FirstDeparture f a L q := by
    refine ⟨⟨hq1,hq.2⟩,⟨u,v,hu',hv',hu0,hv0⟩,?_,?_⟩
    · intro y hy z hz
      linarith only [ordered (by norm_num : (0:ℝ)<0.04) (add_lt_add_right hy.2 a) hz hu',hu0]
    intro y hy z hz
    linarith only [ordered (by norm_num : (0:ℝ)<0.04) (add_lt_add_right hy.1 a) hv' hz,hv0]
  exact Or.inr ⟨q,hcut,fun _ hx => cut_unique hx hcut⟩

end Wits.Gaussian.Local.Low
