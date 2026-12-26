/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferRadius

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {ι : Type} [Fintype ι] {f q v : ι → ℝ} {V W F M b : ℝ}

theorem weighted_row (hf : ∀ i, 0 < f i) (hF : 0 < F) (hv : 0 ≤ V)
    (hs : (∑ i, f i * v i^2) ≤ V^2) (hr : (∑ i, q i^2 / f i) ≤ 0.16/F) :
    |∑ i, q i * v i| ≤ sqrt (0.16/F)*V := by
  let u := fun i => q i/sqrt (f i)
  let w := fun i => sqrt (f i)*v i
  have h₁ : (∑ i, u i^2) ≤ 0.16/F := by
    simpa only [u,div_pow,Real.sq_sqrt (hf _).le] using hr
  have h₂ : (∑ i, w i^2) ≤ V^2 := by
    simpa only [w,mul_pow,Real.sq_sqrt (hf _).le] using hs
  have ht : (∑ i, q i*v i) = ∑ i, u i*w i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold u w
    rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.2 (hf i)).ne']
  rw [ht]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w).trans
    (mul_le_mul h₁ h₂ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

theorem cut_error (hf : ∀ i, 0 < f i) (hF : 0 < F) (i : ι) (hi : F ≤ f i)
    (hs : (∑ j, f j * v j^2) ≤ V^2) (hb : Fine.size V W ≤ Fine.rad b) :
    |v i| ≤ Fine.rad b / sqrt F := by
  have hh := (Finset.single_le_sum (f:=fun j => f j * v j^2)
    (fun j _ => mul_nonneg (hf j).le (sq_nonneg _)) (Finset.mem_univ i)).trans hs
  rw [le_div_iff₀ (Real.sqrt_pos.2 hF)]
  apply le_trans _ hb
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,sq_abs,Real.sq_sqrt hF.le]
  linarith only [hh,mul_le_mul_of_nonneg_right hi (sq_nonneg (v i)),sq_nonneg W]

theorem pair_radius (hF : 0 < F) (hM : 0 < M) (hb : Fine.size V W ≤ Fine.rad b) :
    sqrt (0.16/F)*V + sqrt (1/M)*W ≤ Fine.rad b * sqrt (0.16/F+1/M) := by
  have hh := pair_cauchy (sqrt (0.16/F)) (sqrt (1/M)) V W
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at hh
  exact hh.trans (by rw [mul_comm (Fine.rad b)];exact mul_le_mul_of_nonneg_left hb (by positivity))

def packetError (b F M : ℝ) := 1.2e-7 + Fine.rad b * sqrt (0.16/F + 1/M)

end Wits.Gaussian.V14.InlineTransfer
