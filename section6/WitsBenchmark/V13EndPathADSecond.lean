/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADVelocity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem second_sizes (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    |dotV θ i x| ≤ 0.02 ∧ |dotD θ i x| ≤ 0.02 ∧ |argZ θ i x| ≤ 0.5 ∧ |dotZ θ i x| ≤ 0.3 := by
  have hz : ‖(x:ℂ)‖ ≤ 3.5 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hx.trans (by norm_num)
  have hd := disk_real ht
  obtain ⟨_,_,hs,hm,_⟩ := analytic_cell hd hz i
  have hn := node_real_bound (g:=phaseS θ) (fun j => (switch_control hd j).2) hx i
  exact ⟨(Complex.abs_re_le_norm _).trans hn.le,
    (Complex.abs_re_le_norm _).trans (analytic_velocity hd hx i).2.le,
    (Complex.abs_re_le_norm _).trans hs.le,(Complex.abs_re_le_norm _).trans hm.le⟩

theorem rateE_bound (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    |dotE θ i x| < 10 := by
  obtain ⟨hn,hd,hz,hm⟩ := second_sizes ht hx i
  obtain ⟨_,hv,hl,_⟩ := phase_sizes ht hx i
  have hL := wide_len ht i
  have hh := (length_full ht i).2.le
  have hs := pow_le_pow_left₀ (by norm_num) (length_full ht i).1.le 2
  have ha := (abs_add_le (dotV θ i x*argZ θ i x) (argV θ i x*dotZ θ i x))
  rw [abs_mul,abs_mul] at ha
  have h₁ := ha.trans (add_le_add (mul_le_mul hn hz (abs_nonneg _) (by norm_num))
    (mul_le_mul hv hm (abs_nonneg _) (by norm_num)))
  rw [dotE]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_div,abs_pow,abs_of_pos hL,←lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  refine (abs_sub _ _).trans_lt ?_
  simp only [abs_mul,abs_of_pos hL,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine lt_of_le_of_lt (b:=((0.02*0.5+1.34*0.3)*2*9.04+1.34*0.5*2*1.34:ℝ)) ?_ ?_
  · gcongr
  exact lt_of_lt_of_le (by norm_num : _ < (10-0.02)*(6.58:ℝ)^2)
    (mul_le_mul (by linarith only [hd]) hs (by norm_num) (by linarith only [hd]))

theorem phase_ell_derivative (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    |deriv (fun t : ℝ => (ell i t x).re) θ| < 10 := by
  change |deriv (fun t => argE t i x) θ| < 10
  rw [(rateE_diff ht i x).deriv]
  exact rateE_bound ht hx i

end Wits.Gaussian.V13.FixedPath
