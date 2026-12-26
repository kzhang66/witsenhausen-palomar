/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingFrontRisk

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {θ : ℝ}

def factorFee (θ l : ℝ) := (1+(l+0.46)/θ)^2/l * exp (-(l*(1.45+1.5)))

theorem exp_reserve : 200000 < exp (4.2*(1.45+1.5)) := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
    (by linarith only [Real.exp_one_gt_d9] : 2.718 ≤ exp 1) 12
  have ht := mul_le_mul he (Real.add_one_le_exp (0.39:ℝ)) (by norm_num) (by positivity)
  rw [← Real.exp_nat_mul,← Real.exp_add,show ((12:ℕ):ℝ)*1+0.39=4.2*(1.45+1.5) by norm_num] at ht
  exact lt_of_lt_of_le (by norm_num) ht

theorem max_reserve (ht : 0.61 ≤ θ) : IsGreatest (factorFee θ '' Ici 4.2) (factorFee θ 4.2) := by
  have hθ : 0 < θ := by linarith
  refine ⟨mem_image_of_mem _ (mem_Ici.mpr le_rfl),?_⟩
  rintro _ ⟨l,hl,rfl⟩
  have hl' : 4.2 ≤ l := hl
  have hp : 0 < l := by linarith
  have hs : 1+(l+0.46)/θ ≤ l/4.2*(1+(4.2+0.46)/θ) := by
    field_simp
    have ht' := mul_nonneg (sub_nonneg.mpr hl') hθ.le
    nlinarith
  have hz : l/4.2 ≤ exp ((l-4.2)*(1.45+1.5)) :=
    le_trans (by rw [div_le_iff₀ (by norm_num)];linarith only [hl']) (Real.add_one_le_exp _)
  unfold factorFee
  calc
    _ ≤ (l/4.2*(1+(4.2+0.46)/θ))^2/l * exp (-(l*(1.45+1.5))) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) hp.le) (exp_pos _).le
    _ = (1+(4.2+0.46)/θ)^2/4.2 * (l/4.2*exp (-(l*(1.45+1.5)))) := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (mul_le_mul_of_nonneg_right hz (exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      congr 1
      ring

theorem reserve (ht : 0.61 ≤ θ) : 3.3 * sSup (factorFee θ '' Ici 4.2) < 0.001 := by
  rw [(max_reserve ht).csSup_eq,factorFee,Real.exp_neg,← div_eq_mul_inv,← mul_div_assoc,
    div_lt_iff₀ (exp_pos _)]
  have hh : (1+(4.2+0.46)/θ)^2 ≤ 9^2 := by
    have hθ : 0 < θ := by linarith
    exact pow_le_pow_left₀ (by positivity)
      (by rw [← le_sub_iff_add_le',div_le_iff₀ hθ];linarith) _
  rw [← mul_div_assoc,div_lt_iff₀ (by norm_num)]
  linarith only [exp_reserve,hh]

theorem further_deficit (hy : 1.5 ≤ y) (hb : 0.5 < B) :
    (3.3 * exp (-(4.2*(1.45+y))))/B < 0.00004 := by
  have ht := exp_reserve.trans_le (exp_le_exp.mpr (show 4.2*(1.45+1.5) ≤ 4.2*(1.45+y) by linarith))
  rw [div_lt_iff₀ (by linarith : 0 < B),Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  nlinarith only [hb,ht,mul_pos (sub_pos.mpr hb) (sub_pos.mpr ht)]


end Wits.Gaussian.V14.Geo.OuterTrial
