/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeV14RowCurvature
public import Wits.V13FiniteLog

@[expose] public section

open MeasureTheory ProbabilityTheory
namespace Wits.Gaussian.V14
open Central Real
theorem density_identity (p : Parameters) (x : ℝ) :
    dens p x = (sqrt (2*Real.pi)*p.σ)⁻¹*exp (-x^2/(2*p.σ^2)) := by
  have hc_ : ∀ (m v x : ℝ) (h : 0 ≤ v), ProbabilityTheory.gaussianPDFReal m (⟨v,h⟩ : NNReal) x = (Real.sqrt (2*Real.pi*v))⁻¹*Real.exp (-(x-m)^2/(2*v)) := fun _ _ _ _ => rfl
  simp only [dens,hc_,NNReal.coe_mk,sub_zero,Real.sqrt_mul
    (by positivity : 0 ≤ 2*Real.pi),Real.sqrt_sq p.hs.le]

end Wits.Gaussian.V14

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

open Central
def lowExp (n : ℕ) (x : ℝ) := 2.718^n * (1+x/8+(x/8)^2/2)^8
def highExp (n : ℕ) (y : ℝ) :=
  2.7183^n * ((∑ i ∈ Finset.range 6, y^i / (i.factorial:ℝ)) + y^6 * 7 / 4320)

theorem exp_window (n : ℕ) (h0 : 0 ≤ x) (h1 : y ≤ 1) (hx : n+x ≤ z) (hy : z ≤ n+y) :
    lowExp n x ≤ Real.exp z ∧ Real.exp z ≤ highExp n y := by
  have h2 : 0 ≤ y := by linarith
  constructor
  · apply le_trans _ (Real.exp_le_exp.mpr hx)
    rw [Real.exp_add,show Real.exp (n:ℝ) = Real.exp 1 ^ n by
      rw [← Real.exp_nat_mul,mul_one]]
    have he : Real.exp x = Real.exp (x/8)^8 := by
      rw [← Real.exp_nat_mul];norm_num;ring
    rw [he]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num)
       (show (2.718:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) _)
      (pow_le_pow_left₀ (by positivity) (Real.quadratic_le_exp_of_nonneg (by positivity)) _)
      (by positivity) (by positivity)
  apply le_trans (Real.exp_le_exp.mpr hy)
  rw [Real.exp_add,show Real.exp (n:ℝ) = Real.exp 1 ^ n by
    rw [← Real.exp_nat_mul,mul_one]]
  apply mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le
    (show Real.exp 1 ≤ 2.7183 by linarith [Real.exp_one_lt_d9]) _) _
      (Real.exp_pos _).le (by positivity)
  have h := Real.exp_bound' h2 h1 (by decide : 0 < 6)
  norm_num [Nat.factorial] at h ⊢
  exact h

theorem density_window {a b : ℝ} (n : ℕ) (x y : ℝ) (h0 : 0 ≤ x) (h1 : y ≤ 1)
    (hx : n+x ≤ u^2/50) (hy : u^2/50 ≤ n+y)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : a*highExp n y ≤ 0.3989/5) (hu : 0.4/5 ≤ b*lowExp n x) :
    dens classical u ∈ Icc a b := by
  have h := exp_window n h0 h1 hx hy
  have he : dens classical u = unitFactor / 5 / Real.exp (u^2/50) := by
    rw [Wits.Gaussian.V14.density_identity,show classical.σ = 5 by rfl,neg_div,Real.exp_neg]
    unfold unitFactor
    norm_num [div_eq_mul_inv,mul_inv_rev,mul_comm]
  have hf : 0.3989 < unitFactor := by simpa [unitFactor,one_div] using Cert.normalizer
  rw [he,mem_Icc,le_div_iff₀ (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  exact ⟨(mul_le_mul_of_nonneg_left h.2 ha).trans (hl.trans (by linarith)),
    (show unitFactor/5 ≤ 0.4/5 by linarith [V13.Fin.factor]).trans
      (hu.trans (mul_le_mul_of_nonneg_left h.1 hb))⟩

def cut : Fin 6 → ℝ := ![pc1.1,pc2.1,pc3.1,pc4.1,pc5.1,pc6.1]
def width : Fin 6 → ℝ := ![1.04e-9,1.08e-9,1.27e-9,4.56e-9,2.73e-7,1.19e-4]
def lowD : Fin 6 → ℝ := ![0.0641,0.0109,2.67e-4,6.71e-7,1.04e-10,5.49e-16]
def highD : Fin 6 → ℝ := ![0.0645,0.0111,2.71e-4,6.8e-7,1.07e-10,5.65e-16]

theorem density0 : dens classical (cut 0 - width 0) ∈ Icc (lowD 0) (highD 0) := by
  change dens classical (pc1.1 - 1.04e-9) ∈ Icc (0.0641:ℝ) 0.0645
  apply density_window 0 0.2170 0.2171 <;>
    norm_num [cut,width,lowD,highD,pc1,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]

theorem density1 : dens classical (cut 1 - width 1) ∈ Icc (lowD 1) (highD 1) := by
  change dens classical (pc2.1 - 1.08e-9) ∈ Icc (0.0109:ℝ) 0.0111
  apply density_window 1 0.9854 0.9855 <;>
    norm_num [cut,width,lowD,highD,pc2,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]

theorem density2 : dens classical (cut 2 - width 2) ∈ Icc (lowD 2) (highD 2) := by
  change dens classical (pc3.1 - 1.27e-9) ∈ Icc (2.67e-4:ℝ) 2.71e-4
  apply density_window 5 0.6935 0.6936 <;>
    norm_num [cut,width,lowD,highD,pc3,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]

theorem density3 : dens classical (cut 3 - width 3) ∈ Icc (lowD 3) (highD 3) := by
  change dens classical (pc4.1 - 4.56e-9) ∈ Icc (6.71e-7:ℝ) 6.8e-7
  apply density_window 11 0.6826 0.6827 <;>
    norm_num [cut,width,lowD,highD,pc4,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]

theorem density4 : dens classical (cut 4 - width 4) ∈ Icc (lowD 4) (highD 4) := by
  change dens classical (pc5.1 - 2.73e-7) ∈ Icc (1.04e-10:ℝ) 1.07e-10
  apply density_window 20 0.4442 0.4443 <;>
    norm_num [cut,width,lowD,highD,pc5,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]

theorem density5 : dens classical (cut 5 - width 5) ∈ Icc (lowD 5) (highD 5) := by
  change dens classical (pc6.1 - 1.19e-4) ∈ Icc (5.49e-16:ℝ) 5.65e-16
  apply density_window 32 0.5972 0.5973 <;>
    norm_num [cut,width,lowD,highD,pc6,lowExp,highExp,Finset.sum_range_succ,Nat.factorial]

theorem density_checks (i : Fin 6) :
    dens classical (cut i - width i) ∈ Icc (lowD i) (highD i) := by
  fin_cases i
  · exact density0
  · exact density1
  · exact density2
  · exact density3
  · exact density4
  · exact density5
end Wits.Gaussian.V14.ClassicalBounds
