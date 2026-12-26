/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRowClosed
public import WitsBenchmark.PracEvery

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

variable {r t b c : ℝ}

def bin (r : ℝ) := (⌊100*r⌋:ℝ)/100
def quadratic (r s y : ℝ) := r+(0.35-r)*(y/0.972)^2+0.04*(s-y)^2
def profileD (r s : ℝ) := sInf (quadratic r s '' Icc 0 0.972)
def profileAt (h : ℝ → ℝ) (a x : ℝ) :=
  if R h a < 0.16 then target (balance h a) |x-a| else profileD (bin (R h a)) |x-a|

theorem bin_lower (r : ℝ) : bin r ≤ r := by unfold bin;linarith [Int.floor_le (100*r)]

theorem bin_cap (hr : r < 0.35) : bin r ≤ 0.34 := by
  have hh : ⌊100*r⌋ < 35 := Int.floor_lt.mpr (by norm_num;linarith)
  have hx : (⌊100*r⌋:ℝ) ≤ 34 := by exact_mod_cast (show ⌊100*r⌋ ≤ 34 by omega)
  unfold bin;linarith

theorem profile_le (r s : ℝ) (ht : t ∈ Icc (0:ℝ) 0.972) :
    profileD r s ≤ quadratic r s t := by
  have hc : Continuous (quadratic r s) := by unfold quadratic;fun_prop
  exact csInf_le (isCompact_Icc.image hc).bddBelow (mem_image_of_mem _ ht)

theorem bin_on_branch (hf : Forced (R h)) (ha : Center (R h) a)
    (hu : u ∈ basin (R h) a) (x : ℝ) :
    profileD (bin (R h a)) |x-a| ≤ R h u+0.04*(x-u)^2 := by
  have hd := ((hf.radius ha hu).trans reach_bounds.2).le
  have he := hf.increase ha hu
  have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (x-a) (u-a)) 2
  rw [sq_abs,sq_abs,sub_sub_sub_cancel_right] at hs
  have hm : (|u-a|/0.972)^2 ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (by norm_num)).mpr hd)
  apply le_trans (profile_le _ _ (show |u-a| ∈ Icc (0:ℝ) 0.972 from ⟨abs_nonneg _,hd⟩))
  unfold quadratic
  linarith only [he,hs,mul_nonneg (sub_nonneg.mpr (bin_lower (R h a))) (sub_nonneg.mpr hm)]

theorem incident (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a)
    (hu : u ∈ basin (R h) a) (x : ℝ) :
    profileAt h a x ≤ R h u+0.04*(x-u)^2 := by
  unfold profileAt
  split
  next hr => exact (general_rows hc hm hb hg ha hr).1 u x (.inl hu)
  exact bin_on_branch (forced hc hm hb hg) ha hu x

theorem capped (hw : 0 ≤ W) (hs : 3.45 ≤ s) : target W s = 0.45 := by
  rw [target,min_eq_right hs,min_eq_left]
  unfold poly
  linarith

theorem remote_price (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a)
    (hu : u ∈ basin (R h) a) (hx : 3.45 ≤ |x-a|) :
    0.45 ≤ R h u+0.04*(x-u)^2 := by
  rcases lt_or_ge (R h a) 0.16 with ht|ht
  · rw [← capped (accounted hc hb hg a).1 hx]
    exact (general_rows hc hm hb hg ha ht).1 u x (.inl hu)
  have hh := coarse_D (forced hc hm hb hg) ha hu ht x
  have h1 := pow_le_pow_left₀ (by norm_num) hx 2
  rw [sq_abs] at h1
  unfold row at hh
  linarith only [hh,h1]

end Wits.Gaussian.Local.Low
