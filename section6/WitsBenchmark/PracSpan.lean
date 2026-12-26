/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracSwitch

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

variable {b w c : ℝ}

theorem width_at_tie {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hl : 6.193 ≤ s+t) (hu : s+t ≤ 7.222) (h1 : 0.036*s^2 < 0.16+0.04*t^2)
    (h2 : 0.036*t^2 < 0.16+0.04*s^2) : s ∈ Ioo (2.5:ℝ) 4 := by
  constructor
  · apply lt_of_not_ge
    intro hx
    have hh : 3.693 ≤ t := by linarith
    nlinarith
  apply lt_of_not_ge
  intro hx
  have hh : t ≤ 3.222 := by linarith
  nlinarith

theorem exact_width (hf : Forced (R h)) (ha : Center (R h) a) (hb : Center (R h) b)
    (hr : R h a < 0.16) (hr' : R h b < 0.16) (hl : 6.193 ≤ b-a) (hs : b-a ≤ 7.222)
    (hx : x ∈ Icc a b) (hu : u ∈ basin (R h) a) (hw : w ∈ basin (R h) b)
    (ho : Opt 0.04 (R h) x u) (ho' : Opt 0.04 (R h) x w) :
    x-a ∈ Ioo (2.5:ℝ) 4 ∧ b-x ∈ Ioo (2.5:ℝ) 4 := by
  have h1 := (coarse_row hf ha hu x).trans (ho b)
  have h2 := (coarse_row hf hb hw x).trans (ho' a)
  unfold row at *
  have hx' : 0.036*(x-a)^2 < 0.16+0.04*(b-x)^2 := by linarith only [h1,hr']
  have hy' : 0.036*(b-x)^2 < 0.16+0.04*(x-a)^2 := by linarith only [h2,hr]
  have hy := sub_nonneg.mpr hx.1
  have hz := sub_nonneg.mpr hx.2
  exact ⟨width_at_tie hy hz (by linarith) (by linarith) hx' hy',
    width_at_tie hz hy (by linarith) (by linarith) hy' hx'⟩

def OneSide (f : ℝ → ℝ) (c x : ℝ) :=
  (∃! u, Opt 0.04 f x u) ∧ ∀ u, Opt 0.04 f x u → u ∈ basin f c

def Tie (f : ℝ → ℝ) (x : ℝ) := ∃ u w, u < w ∧ Opt 0.04 f x u ∧ Opt 0.04 f x w

def ExactlyTwo (f : ℝ → ℝ) (a b x : ℝ) :=
  ∃ u ∈ basin f a, ∃ w ∈ basin f b, u < w ∧ ∀ z, Opt 0.04 f x z ↔ z=u ∨ z=w

def SingleSwitch (f : ℝ → ℝ) (a b : ℝ) :=
  (∀ x ∈ Icc a b, ∀ u, Opt 0.04 f x u → u ∈ basin f a ∨ u ∈ basin f b) ∧
  ∃ x ∈ Icc a b, x-a ∈ Ioo (2.5:ℝ) 4 ∧ b-x ∈ Ioo (2.5:ℝ) 4 ∧
    ExactlyTwo f a b x ∧ (∀ y ∈ Icc a b, Tie f y ↔ y=x) ∧
    (∀ y ∈ Ico a x, OneSide f a y) ∧ ∀ y ∈ Ioc x b, OneSide f b y

theorem one_of_all (hf : Forced f) (hex : ∃ u, Opt 0.04 f x u)
    (hall : ∀ u, Opt 0.04 f x u → u ∈ basin f a) : OneSide f a x := by
  obtain ⟨u,ho⟩ := hex
  exact ⟨⟨u,ho,fun w hw => unique_branch hf (hall w hw) (hall u ho) hw ho⟩,hall⟩

theorem no_second (hs : OneSide f a x) : ¬ Tie f x := by
  rintro ⟨v,w,h,hv,hw⟩
  exact h.ne (hs.1.unique hv hw)

end Wits.Gaussian.Local.Low
