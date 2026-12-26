/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathYCross

@[expose] public section

/-! ### V13EndPathYAllowance -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def matrixPad : ℝ := 1/10^24

theorem absolute_energy (u : Fin 11 → ℝ) :
    (∑ i, |u i|)^2 ≤ 11*∑ i, u i^2 := by
  have ha := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 11 => (1:ℝ)) (fun i => |u i|)
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,Nat.cast_ofNat,sq_abs] using ha

theorem error_allowance {A B : RM} (h : ∀ i j, |A i j - B i j| ≤ matrixPad)
    (u : Fin 11 → ℝ) : |quad11 A u-quad11 B u| ≤ (11*matrixPad)*∑ i, u i^2 := by
  have ht : |quad11 A u-quad11 B u| ≤ matrixPad*(∑ i, |u i|)^2 := by
    rw [quad11,quad11,←Finset.sum_sub_distrib,sq,Finset.sum_mul,Finset.mul_sum]
    refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i => (∑ j, A i j*(u i*u j)) - ∑ j, B i j*(u i*u j))) ?_
    refine Finset.sum_le_sum fun i _ => ?_
    rw [←Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
    refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j => A i j*(u i*u j)-B i j*(u i*u j))) ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [←sub_mul,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (h i j) (by positivity)
  refine ht.trans ((mul_le_mul_of_nonneg_left (absolute_energy u)
    (by norm_num [matrixPad])).trans_eq ?_)
  ring

theorem room_above {A B : RM} (he : ∀ i j, |A i j-B i j| ≤ matrixPad)
    (u : Fin 11 → ℝ)
    (hb : quad11 B u ≤ quad11 (valueMat (get11 outerN)) (fun i => |u i|)) :
    quad11 A u ≤ 0.000430*∑ i, u i^2 := by
  have hh := (abs_le.mp (error_allowance he u)).2
  unfold matrixPad at hh
  have hp : 0 ≤ ∑ i, u i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith only [hp,hh,hb,finite_gram u]

theorem room_below {A B : RM} (he : ∀ i j, |A i j-B i j| ≤ matrixPad)
    (h : crossAdmits B) (u : Fin 11 → ℝ) :
    0.0535*(∑ i, u i^2) ≤ quad11 A u := by
  have hh := (abs_le.mp (error_allowance he u)).1
  unfold matrixPad at hh
  have hp : 0 ≤ ∑ i, u i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith only [hp,hh,finite_cross h u]

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathYQuadratic -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def nodeForm (w : Fin 13 → Fin 48 → ℝ) (g : Fin 13 → Fin 48 → Fin 11 → ℝ)
    (k l : Fin 11) := ∑ i, ∑ j, w i j*(g i j k*g i j l)

theorem gram_node (w : Fin 13 → Fin 48 → ℝ) (g : Fin 13 → Fin 48 → Fin 11 → ℝ)
    (u : Fin 11 → ℝ) :
    (∑ i, ∑ j, w i j * (∑ k, g i j k*u k)^2) = quad11 (nodeForm w g) u := by
  have he (i : Fin 13) (j : Fin 48) :
      w i j * (∑ k, g i j k*u k)^2 =
      ∑ k, ∑ l, w i j*(g i j k*g i j l)*(u k*u l) := by
    rw [sq,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp_rw [he]
  calc
    _ = ∑ k, ∑ i, ∑ j, ∑ l, w i j*(g i j k*g i j l)*(u k*u l) := by
      rw [Finset.sum_comm (f:=fun k i => ∑ j, ∑ l, w i j*(g i j k*g i j l)*(u k*u l))]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      unfold quad11 nodeForm
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm (f:=fun l i => ∑ j, w i j*(g i j k*g i j l)*(u k*u l))]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem gram_absolute {w W : Fin 13 → Fin 48 → ℝ}
    {g b : Fin 13 → Fin 48 → Fin 11 → ℝ}
    (hp : ∀ i j, 0 ≤ w i j) (hw : ∀ i j, w i j ≤ W i j)
    (hg : ∀ i j k, |g i j k| ≤ b i j k) (u : Fin 11 → ℝ) :
    (∑ i, ∑ j, w i j * (∑ k, g i j k*u k)^2) ≤
    quad11 (nodeForm W b) (fun k => |u k|) := by
  rw [←gram_node]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine mul_le_mul (hw i j) ?_ (sq_nonneg _) ((hp i j).trans (hw i j))
  rw [←sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun k => g i j k*u k)) ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hg i j k) (abs_nonneg _)

end Wits.Gaussian.V13.FixedPath
end
end
