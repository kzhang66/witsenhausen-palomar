/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPick
public import WitsBenchmark.PracMultiplier

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem d_bin (hr : 0.16 ≤ r) : 0.16 ≤ bin r := by
  have hi : (16:ℤ) ≤ ⌊100*r⌋ := Int.le_floor.mpr (by norm_num;linarith)
  have hi' : (16:ℝ) ≤ ⌊100*r⌋ := by exact_mod_cast hi
  unfold bin;linarith

theorem d_up (hr : r ≤ 0.35) (hs : 0 ≤ s) (hst : s ≤ t) :
    profileD r s ≤ profileD r t := by
  obtain ⟨d,hd,he⟩ := attained r t
  rw [he]
  have hu := le_min hs hd.1
  have hm := min_le_right s d
  refine (profile_le r s ⟨hu,hm.trans hd.2⟩).trans ?_
  have hc := pow_le_pow_left₀ hu hm 2
  have hv : (s-min s d)^2 ≤ (t-d)^2 := by
    rcases le_total s d with hh|hh
    · rw [min_eq_left hh,sub_self,zero_pow (by decide:2≠0)]
      exact sq_nonneg _
    rw [min_eq_right hh]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hh) (sub_le_sub_right hst _) 2
  unfold quadratic
  rw [div_pow,div_pow]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hc (by norm_num)) (by linarith)))
    (mul_le_mul_of_nonneg_left hv (by norm_num))

theorem d_lower (hr : 0.16 ≤ r) (s : ℝ) :
    0.16+0.033*s^2 ≤ profileD r s := by
  obtain ⟨d,hd,he⟩ := attained r s
  have h1 := mul_nonneg (sub_nonneg.mpr hr)
    (sub_nonneg.mpr (pow_le_pow_left₀ hd.1 hd.2 2))
  rw [he,quadratic,div_pow]
  have hb : 0.16+0.2*d^2 ≤ r+(0.35-r)*(d^2/0.972^2) := by
    norm_num
    linarith only [h1,sq_nonneg d]
  linarith only [hb,sq_nonneg (s-6*d),sq_nonneg s]

theorem d_far (hr : 0.16 ≤ r) (hs : 2.4 ≤ s) : 0.35 < profileD r s := by
  linarith only [d_lower hr s,pow_le_pow_left₀ (by norm_num) hs 2]

theorem d_near (hr : r ≤ 0.34) (hs : 0 ≤ s) (hs' : s ≤ 0.04) :
    profileD r s < 0.35 := by
  apply lt_of_le_of_lt (profile_le r s (show (0:ℝ) ∈ Icc (0:ℝ) 0.972 from ⟨le_rfl,by norm_num⟩))
  unfold quadratic
  linarith only [hr,pow_le_pow_left₀ hs hs' 2]

def rawG (w s : ℝ) := poly w (min s 3.45)

theorem g_up (hw : 0 ≤ w) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 3.49) :
    poly w s < poly w t := by
  have ha : 0 < t^2-s^2 := sub_pos.mpr (pow_lt_pow_left₀ hst hs (by decide : 2 ≠ 0))
  have hb : 0 < 0.003*w + 0.038425-0.000004*(t^2+s^2) := by
    linarith only [hw,pow_le_pow_left₀ hs (hst.le.trans ht) 2,pow_le_pow_left₀ (hs.trans hst.le) ht 2]
  unfold poly
  linarith only [mul_pos ha hb]

theorem raw_up (hw : 0 ≤ w) (hs : 0 ≤ s) (hst : s ≤ t) :
    rawG w s ≤ rawG w t := by
  rcases (min_le_min_right 3.45 hst).eq_or_lt with h|h
  · unfold rawG;rw [h]
  exact (g_up hw (le_min hs (by norm_num)) h ((min_le_right t _).trans (by norm_num))).le

end Wits.Gaussian.Local.Sites
