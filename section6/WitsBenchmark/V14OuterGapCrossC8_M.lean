/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14OuterGapCrossRaw_M

@[expose] public section

/-! ### V14OuterGapCrossC8 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Gap.Cross
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

def boundC8 : Tree := (.leaf 276 25 6)

theorem readyC8 : verify 4034 400 905 859 887 764 790 boundC8 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Gap.Cross
end
end

/-! ### V14OuterGapCrossC9 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Gap.Cross
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

def boundC9 : Tree := (.leaf 246 5 36)

theorem readyC9 : verify 4034 400 905 859 873 790 803 boundC9 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Gap.Cross
end
end

/-! ### V14OuterGapCrossC10 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Gap.Cross
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

def boundC10 : Tree := (.splitL 809 (.leaf 235 3 64) (.splitA 862 (.splitL 812 (.leaf 232 3 65) (.splitA 860 (.leaf 229 1 197) (.leaf 230 1 196))) (.splitL 812 (.leaf 235 3 64) (.splitA 864 (.splitL 814 (.leaf 232 3 65) (.leaf 231 1 195)) (.splitL 814 (.leaf 235 3 64) (.leaf 233 1 193))))))

theorem readyC10 : verify 4034 400 905 859 866 803 816 boundC10 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Gap.Cross
end
end

/-! ### V14OuterGapCrossC11 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Gap.Cross
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

def boundC11 : Tree := (.splitL 809 (.leaf 241 3 62) (.splitA 869 (.splitL 812 (.leaf 238 3 63) (.splitA 867 (.leaf 234 1 192) (.splitL 814 (.leaf 235 3 64) (.leaf 235 1 191)))) (.splitL 812 (.leaf 238 3 63) (.splitA 871 (.splitL 814 (.leaf 238 3 63) (.leaf 236 1 190)) (.leaf 238 1 188)))))

theorem readyC11 : verify 4034 400 905 866 873 803 816 boundC11 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Gap.Cross
end
end

/-! ### V14OuterGapCrossC12 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Gap.Cross
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

def boundC12 : Tree := (.splitL 803 (.leaf 261 10 17) (.splitA 880 (.splitL 809 (.leaf 246 5 36) (.splitA 876 (.splitL 812 (.leaf 241 5 37) (.splitA 874 (.leaf 238 1 188) (.leaf 240 1 186))) (.splitL 812 (.leaf 246 5 36) (.splitA 878 (.leaf 241 1 185) (.leaf 243 1 183))))) (.splitL 809 (.leaf 251 10 18) (.splitA 883 (.leaf 245 1 181) (.leaf 248 1 178)))))

theorem readyC12 : verify 4034 400 905 873 887 790 816 boundC12 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Gap.Cross
end
end

/-! ### V14OuterGapCrossC13 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Gap.Cross
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

def boundC13 : Tree := (.splitL 712 (.leaf 401 50 1) (.splitA 943 (.splitL 764 (.leaf 351 50 2) (.splitA 915 (.splitL 790 (.leaf 301 50 3) (.splitA 901 (.splitL 803 (.leaf 276 25 6) (.splitA 894 (.splitL 809 (.leaf 256 15 12) (.splitA 890 (.leaf 250 3 59) (.leaf 253 3 58))) (.leaf 259 3 56))) (.leaf 271 2 78))) (.leaf 301 25 5))) (.leaf 351 50 2)))

theorem readyC13 : verify 4034 400 905 887 1000 608 816 boundC13 = true := by decide +kernel

end Wits.Gaussian.V14.Outer.Gap.Cross
end
end

/-! ### V14OuterGapCrossMargin -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Cross

variable {A B D U M n : ℕ} {d s : ℝ}

def upper (s D d : ℝ) := 0.22+0.04*d*(2*(s-D)-d)
def bound (A B D U : ℕ) :=
  0.22+0.04*((tick U-tick D)^2-(tick (delta A B D U))^2)

theorem separation (hd : d ∈ Icc (tick A) (tick B)) (D U : ℕ) :
    tick (delta A B D U) ≤ |(tick U-tick D)-d| := by
  have hh := le_abs_self ((tick U-tick D)-d)
  have hi := neg_le_abs ((tick U-tick D)-d)
  unfold delta
  rw [show tick (max (A+D-U) (U-(D+B))) = max (tick (A+D-U)) (tick (U-(D+B))) from
    (show Monotone tick from fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h)
      (by norm_num)).map_max]
  apply max_le
  · rcases le_total U (A+D) with h|h
    · unfold tick at *
      rw [Nat.cast_sub h]
      push_cast
      linarith only [hi,hd.1]
    · rw [Nat.sub_eq_zero_of_le h,show tick 0 = 0 by norm_num [tick]]
      exact abs_nonneg _
  · rcases le_total (D+B) U with h|h
    · unfold tick at *
      rw [Nat.cast_sub h]
      push_cast
      linarith only [hh,hd.2]
    · rw [Nat.sub_eq_zero_of_le h,show tick 0 = 0 by norm_num [tick]]
      exact abs_nonneg _

theorem upper_bound (hd : d ∈ Icc (tick A) (tick B)) (hs : s ≤ tick U) (D : ℕ) :
    upper s (tick D) d ≤ bound A B D U := by
  have hh := pow_le_pow_left₀ (tick_nonneg _) (separation hd D U) 2
  rw [sq_abs] at hh
  unfold upper bound
  linarith only [hh,mul_le_mul_of_nonneg_right hs ((tick_nonneg _).trans hd.1)]

theorem integer_bound (h : D ≤ U)
    (hx : (220000+100*M+4*(U-D)^2)*unit <
      1000000*n + 4*(delta A B D U)^2*unit) :
    bound A B D U + (M:ℝ)/10000 < val n := by
  have hh := Nat.cast_lt (α:=ℝ) |>.mpr hx
  unfold bound tick
  rw [val,lt_div_iff₀ unit_pos]
  push_cast [Nat.cast_sub h] at hh
  linarith only [hh]

end Cross
end Gap

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterGapCrossRatio -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Cross

open Parameters Central
variable {p : Parameters} {a r s : ℝ}

def exponent (r s : ℝ) := (2*r+s)*s/50

theorem translation (hp : p.σ = 5) (hs : 0 ≤ s) (r : ℝ) :
    Q p (r+s) ≤ Real.exp (-exponent r s)*Q p r := by
  rw [Q_shift,Q_eq,←integral_const_mul]
  have hi : Integrable (dens p) := integrable_gaussianPDFReal _ _
  apply integral_mono_of_nonneg (.of_forall fun _ => gaussianPDFReal_nonneg ..)
    ((hi.const_mul _).integrableOn)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change dens p (x+s) ≤ _
  rw [dens_change hp]
  apply mul_le_mul_of_nonneg_right _ (gaussianPDFReal_nonneg ..)
  apply Real.exp_le_exp.mpr
  unfold exponent
  linarith only [mul_le_mul_of_nonneg_right (show r < x from hx).le hs]

theorem tail (hp : p.σ = 5) (hs : 0 ≤ s) (r : ℝ) :
    Real.exp (exponent r s) ≤ Q p r / Q p (r+s) := by
  have hh := translation hp hs r
  rw [Real.exp_neg,←div_eq_inv_mul,le_div_iff₀ (Real.exp_pos _),mul_comm] at hh
  rw [le_div_iff₀ (Q_pos _ _)]
  exact hh

theorem large (h : 5 ≤ a) : 100 ≤ Real.exp a := by
  have he := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5
  rw [←Real.exp_nat_mul,mul_one] at he
  exact le_trans (by norm_num) (he.trans (Real.exp_le_exp.mpr (by norm_num;assumption)))

theorem constant : 2950 ≤ 0.99*Real.exp 8 := by
  have he := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 8
  rw [←Real.exp_nat_mul,mul_one] at he
  push_cast at he
  linarith only [he]

theorem mass_ratio (hp : p.σ = 5) (hs : 3.25 ≤ s) (hr : 39.76 ≤ r) :
    2950 * Real.exp (exponent r s - 8) ≤ Q p r / Q p (r+s) - 1 := by
  have hx : 5 ≤ exponent r s := by
    unfold exponent
    linarith only [mul_le_mul (by linarith : 82 ≤ 2*r+s) hs (by norm_num) (by linarith)]
  apply (mul_le_mul_of_nonneg_right constant (Real.exp_pos _).le).trans
  rw [mul_assoc,←Real.exp_add,show 8+(exponent r s - 8) = exponent r s by ring]
  linarith only [large hx,tail hp (by linarith : 0 ≤ s) r]

end Cross
end Gap

end Wits.Gaussian.V14.Outer
end
end
