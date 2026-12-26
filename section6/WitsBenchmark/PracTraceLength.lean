/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTraceCost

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

def CapData (f : ℝ → ℝ) (a x : ℝ) :=
  BranchData f a x ∧ |inverseBranch f a x-a| < 0.175 ∧
    0.9294 < deriv (deriv f) (inverseBranch f a x)/2

theorem packet_bill (ht : T ∈ p.canonical) (hc : Center (R (p.fit T)) a)
    (hl : a ∈ Icc l r) (hx : x ∈ Icc l r)
    (hh : ∀ z ∈ Icc l r, CapData (R (p.fit T)) a z) :
    let f := R (p.fit T)
    (∀ z ∈ Icc l r, 0 < deriv (inverseBranch f a) z ∧ deriv (inverseBranch f a) z < 0.042) ∧
    0.04*0.958*(x-a)^2 ≤ row 0.04 f x (inverseBranch f a x) := by
  let f := R (p.fit T)
  let F := inverseBranch f a
  have hf := actual ht
  have h1 (z : ℝ) (hz : z ∈ Icc l r) : 0 < deriv F z ∧ deriv F z < 0.042 := by
    have hv := hh z hz
    obtain ⟨_,_,hp,he⟩ := physical_branch ht hv.1.2.1 hv.1.1
    refine ⟨hp,?_⟩
    unfold F f
    linarith only [he,hp,mul_lt_mul_of_pos_right hv.2.2 hp]
  refine ⟨h1,?_⟩
  have h0 : F a = a := by
    have h2 := (hh a hl).1
    have h3 := hf.minimal hc h2.2.1
    have h4 := h2.1 a
    unfold row at h4
    by_contra hn
    unfold F f at hn
    linarith only [h3,h4,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  have h5 := debt_bound hf h0 hl hx (fun z hz =>
    ⟨(hh z hz).1.1,(hh z hz).1.2.2.2.2.1.differentiableAt,(h1 z hz).2⟩)
  exact le_trans (le_add_of_nonneg_left (R_nn _ _)) h5

theorem packet_length (ht : T ∈ p.canonical) (hc : Center (R (p.fit T)) a)
    (hc' : Center (R (p.fit T)) b)
    (ha : R (p.fit T) a < 0.16) (hb : R (p.fit T) b < 0.16) (hx : r ∈ Icc a b)
    (hs : 6.193 ≤ b-a)
    (hl : ∀ y ∈ Icc a r, CapData (R (p.fit T)) a y)
    (hr : ∀ y ∈ Icc r b, CapData (R (p.fit T)) b y) :
    let f := R (p.fit T)
    2.7 < r-a ∧ 2.7 < b-r ∧
      5.843 < inverseBranch f b r - inverseBranch f a r := by
  have hp := (packet_bill ht hc (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1) hl).2
  have hq := (packet_bill ht hc' (right_mem_Icc.mpr hx.2) (left_mem_Icc.mpr hx.2) hr).2
  have h1 := hl r (right_mem_Icc.mpr hx.1)
  have h2 := hr r (left_mem_Icc.mpr hx.2)
  refine ⟨?_,?_,?_⟩
  · by_contra! he
    have he' : 3.493 ≤ b-r := by linarith only [he,hs]
    have hu := hq.trans (h2.1.1 a)
    unfold row at hu
    linarith only [hu,ha,pow_le_pow_left₀ (sub_nonneg.mpr hx.1) he 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.493) he' 2]
  · by_contra! he
    have he' : 3.493 ≤ r-a := by linarith only [he,hs]
    have hu := hp.trans (h1.1.1 b)
    unfold row at hu
    linarith only [hu,hb,pow_le_pow_left₀ (sub_nonneg.mpr hx.2) he 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.493) he' 2]
  · try dsimp only
    linarith only [hs,(abs_lt.mp h1.2.1).2,(abs_lt.mp h2.2.1).1]

end Wits.Gaussian.Local.Low
