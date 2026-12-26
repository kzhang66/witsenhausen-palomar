/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABRemainder
public import WitsBenchmark.V13EndPathABInterpolation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def tailRate (F : ℂ → ℂ) (r : ℝ) := ∑' k, Trate F (k+7) r
def coef7 (F : ℂ → ℂ) (j : Fin 7) := Taylor7c F j.val
def dpoly7 (p : Fin 7 → ℝ) (r : ℝ) := ∑ j, p j*((j.val:ℝ)*r^(j.val-1))

theorem phase_tail_rate (h : DiskBound f F (10^8)) (hr : |r| ≤ 1) :
    HasDerivAt (fun x => fineRow f x-poly7 (coef7 F) x) (tailRate F r) r := by
  let g := fun k => Tvalue F (k+7)
  let dg := fun k => Trate F (k+7)
  have ht : r ∈ Ioo (-2:ℝ) 2 := ⟨by linarith [(abs_le.mp hr).1],by linarith [(abs_le.mp hr).2]⟩
  have hd (x) (hx : x ∈ Ioo (-2:ℝ) 2) : |x| ≤ 2 := abs_le.mpr ⟨hx.1.le,hx.2.le⟩
  have hs (x) (hx : x ∈ Ioo (-2:ℝ) 2) :
      HasSum (fun k => g k x) (fineRow f x-poly7 (coef7 F) x) := by
    have hh := (hasSum_nat_add_iff' 7).mpr (phase_series h (hd x hx))
    rw [←Fin.sum_univ_eq_sum_range] at hh
    exact hh
  have hm := (hasSum_geometric_of_lt_one (by norm_num [phaseRatio] : 0 ≤ 4*phaseRatio)
    (by norm_num [phaseRatio])).mul_left (10^8*phaseRatio^7*7*2^6)
  have he := hasDerivAt_tsum_of_isPreconnected (g:=g) (g':=dg) hm.summable
    isOpen_Ioo isPreconnected_Ioo (fun k y _ => Tvalue_diff F (k+7) y)
    (fun k y hy => tail_major h k (hd y hy)) ht (hs r ht).summable ht
  apply he.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  exact (hs x hx).tsum_eq.symm

theorem rate_size (h : DiskBound f F (10^8)) (hr : |r| ≤ 1) :
    |tailRate F r| < 1/10^25 := by
  have hm := (hasSum_geometric_of_lt_one (by norm_num [phaseRatio] : 0 ≤ 2*phaseRatio)
    (by norm_num [phaseRatio])).mul_left (10^8*phaseRatio^7*7)
  have hs := Summable.of_norm_bounded hm.summable (fun k => fine_major h k hr)
  rw [←Real.norm_eq_abs]
  exact (hs.hasSum.norm_le_of_bounded hm (fun k => fine_major h k hr)).trans_lt
    (by norm_num [phaseRatio])

theorem poly7_diff (p : Fin 7 → ℝ) (r : ℝ) : HasDerivAt (poly7 p) (dpoly7 p r) r := by
  refine HasDerivAt.fun_sum (A:=fun j : Fin 7 => fun t : ℝ => p j*t^j.val) fun j _ => ?_
  simpa only [mul_one] using (((hasDerivAt_id' r).fun_pow j.val).const_mul (p j))

theorem fine_deriv_tail (h : DiskBound f F (10^8)) (hr : |r| ≤ 1) :
    |deriv (fineRow f) r-dpoly7 (coef7 F) r| < 1/10^25 := by
  have hh := (phase_tail_rate h hr).fun_add (poly7_diff (coef7 F) r)
  simp only [sub_add_cancel] at hh
  rw [hh.deriv,add_sub_cancel_right]
  exact rate_size h hr

end Wits.Gaussian.V13.FixedPath
