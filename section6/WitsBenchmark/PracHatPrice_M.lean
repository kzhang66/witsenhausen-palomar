/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracHats

@[expose] public section

/-! ### PracHatPrice -/
section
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

variable {T : ℝ → ℝ}

theorem sum_two (hw : 0 < w) (hf : ∀ x, 0 ≤ f x) (x : ℝ) (S : Finset ℤ) :
    (∑ i ∈ S, tabulate f w x i) ≤
      hat w (left w x) x*f (left w x)+hat w (right w x) x*f (right w x) := by
  let j := ⌊x/w⌋
  let U : Finset ℤ := {j,j+1}
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (show S ⊆ S ∪ U from Finset.subset_union_left)
    (fun i _ _ => mul_nonneg (hat_nonneg _ _ _) (hf _))) ?_
  have he : ∑ i ∈ U, tabulate f w x i = ∑ i ∈ S ∪ U, tabulate f w x i := by
    apply Finset.sum_subset Finset.subset_union_right
    intro i _ hi
    simp only [U,Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    rw [tabulate,outside_hat hw i hi.1 hi.2,zero_mul]
  rw [← he]
  have hne : j ∉ ({j+1} : Finset ℤ) := by simp
  unfold U
  rw [Finset.sum_insert hne,Finset.sum_singleton]
  unfold tabulate
  rw [Int.cast_add,Int.cast_one,mul_add,mul_one]
  exact le_rfl

theorem segment_price (hw : 0 < w) (hf : ∀ x y, f x ≤ row k h x y)
    (he : f x = row k h x u) :
    hat w (left w x) x*f (left w x)+hat w (right w x) x*f (right w x)
      ≤ f x+k*product w x := by
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hf _ u) (hat_nonneg _ _ _))
    (mul_le_mul_of_nonneg_left (hf _ u) (hat_nonneg _ _ _)))
  rw [he,(edge_weight hw x).1,(edge_weight hw x).2]
  unfold product row right
  apply le_of_eq;field_simp [hw.ne'];ring

def mass (p : Parameters) (w y : ℝ) := ∫ x, hat w y x ∂p.source

theorem interpolation (ht : T ∈ p.canonical) (hw : 0 < w) (S : Finset ℤ) :
    (∑ i ∈ S, mass p w (w*i)*Remote.score p T (p.fit T) (w*i)) ≤
      p.optimum+p.k^2*w^2/6 := by
  let g := Remote.score p T (p.fit T)
  have hi : Integrable g p.source := row_int ht.1 _
  have he : (∫ x, g x ∂p.source) = p.optimum := (J_row ht.1 (p.k^2)).symm.trans ht.2.1
  have hj (i : ℤ) (_ : i ∈ S) : Integrable (fun x => tabulate g w x i) p.source :=
    (hat_int p.source hw (w*i)).mul_const _
  have hp := (product_int p.source hw).const_mul (p.k^2)
  have hh : (∫ x, ∑ i ∈ S, tabulate g w x i ∂p.source) ≤
      ∫ x, (g x+p.k^2*product w x) ∂p.source := by
    apply integral_mono (integrable_finsetSum _ hj) (hi.add hp)
    intro x
    exact (sum_two hw (Central.nonnegative p T) x S).trans
      (segment_price hw (Remote.canonical_policy ht).opt (u := T x) rfl)
  erw [integral_finsetSum S hj,integral_add hi hp,he,integral_const_mul] at hh
  simp only [tabulate,integral_mul_const] at hh
  have hv := mul_le_mul_of_nonneg_left (interpolation_debit p hw) (sq_nonneg p.k)
  unfold product at hh
  exact hh.trans (by linarith only [hv])

end Wits.Gaussian.Local.Sites
end
end

/-! ### PracPaired -/
section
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

open Central

theorem both_exp (x : ℝ) : 2+x^2 ≤ exp x+exp (-x) := by
  have aux (t : ℝ) (ht : 0 ≤ t) : 2+t^2 ≤ exp t+exp (-t) := by
    have h := Real.sum_le_exp_of_nonneg ht 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h,cubic_floor ht]
  rcases le_total 0 x with h|h
  · exact aux x h
  simpa only [neg_sq,neg_neg,add_comm (exp (-x))] using aux (-x) (neg_nonneg.mpr h)

theorem gaussian_pair (hs : p.σ=5) (x y : ℝ) :
    dens p (x+y)+dens p (x-y) =
      dens p x*exp (-(y^2/50))*(exp (x*y/25)+exp (-(x*y/25))) := by
  have hc_ : ∀ (m v x : ℝ) (h : 0 ≤ v), ProbabilityTheory.gaussianPDFReal m (⟨v,h⟩ : NNReal) x = (Real.sqrt (2*Real.pi*v))⁻¹*Real.exp (-(x-m)^2/(2*v)) := fun _ _ _ _ => rfl
  simp only [dens,hc_,NNReal.coe_mk,sub_zero,hs]
  rw [mul_add]
  simp only [mul_assoc,← Real.exp_add]
  ring_nf

def lower (x y : ℝ) := (1-y^2/50)*(1+x^2*y^2/1250)

theorem density_lower (hs : p.σ=5) (x y : ℝ) :
    dens p x*(2*lower x y) ≤ dens p (x+y)+dens p (x-y) := by
  rw [gaussian_pair hs,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ dens p x from gaussianPDFReal_nonneg ..)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (both_exp (x*y/25)) (Real.exp_pos _).le)
  unfold lower
  linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(y^2/50)))
    (show 0 ≤ 2+(x*y/25)^2 by positivity)]

def area (x y : ℝ) := (1-y/0.04)*lower x y
def primitive (x y : ℝ) :=
  y-y^2/(2*0.04)+(x^2/1250-1/50)*(y^3/3-y^4/(4*0.04))
    -x^2/(50*1250)*(y^5/5-y^6/(6*0.04))
def factor (x : ℝ) := 0.04*(1-0.04^2/300+x^2/1250*(0.04^2/6-0.04^4/750))

theorem area_eq (x : ℝ) : (∫ y in Icc (0:ℝ) 0.04, area x y) = factor x/2 := by
  have hd (y : ℝ) : HasDerivAt (primitive x) (area x y) y := by
    have h := hasDerivAt_id' y
    unfold primitive
    convert (((h.sub ((h.pow 2).div_const (2*0.04))).add
      ((((h.pow 3).div_const 3).sub ((h.pow 4).div_const (4*0.04))).const_mul
        (x^2/1250-1/50))).sub
      ((((h.pow 5).div_const 5).sub ((h.pow 6).div_const (6*0.04))).const_mul
        (x^2/(50*1250)))) using 1
    unfold area lower;ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 0.04),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((show Continuous (area x) by unfold area lower;fun_prop).intervalIntegrable _ _)]
  unfold primitive factor
  ring

end Wits.Gaussian.Local.Sites
end
end
