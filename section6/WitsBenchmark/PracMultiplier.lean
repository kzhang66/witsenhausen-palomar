/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCeil_M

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

def multiplier (S : Finset ℤ) (N : ℤ → ℝ) :=
  (count S N + (⌊(480/(10:ℝ)^8)*added S N⌋:ℝ))/10^11

variable {S U : Finset ℤ} {N : ℤ → ℝ}
theorem added_mono (h : S ⊆ U) (hn : ∀ i ∈ U, 0 ≤ N i) : added S N ≤ added U N := by
  obtain ⟨v,hv,hx⟩ := (optimum_shift U hn).2
  rw [hx]
  exact le_trans ((optimum_shift S (fun i hi => hn i (h hi))).1 v hv)
    (Finset.sum_le_sum_of_subset_of_nonneg h fun i hi _ => mul_nonneg (sq_nonneg _) (hn i hi))

theorem multiplier_mono (h : S ⊆ U) (hn : ∀ i ∈ U, 0 ≤ N i) :
    multiplier S N ≤ multiplier U N := by
  have h1 : count S N ≤ count U N :=
    Finset.sum_le_sum_of_subset_of_nonneg h fun i hi _ => hn i hi
  have h2 := Int.floor_mono (mul_le_mul_of_nonneg_left (added_mono h hn)
    (show 0 ≤ (480/(10:ℝ)^8) by norm_num))
  exact div_le_div_of_nonneg_right (add_le_add h1 (Int.cast_le.mpr h2)) (by norm_num)

theorem multiplier_floor (hn : ∀ i ∈ S, 0 ≤ N i) (hv : |v| ≤ 1) :
    multiplier S N ≤ (∑ i ∈ S, N i * (1+0.003*(0.04*((i:ℝ)+v))^2))/10^11 := by
  have h0 := mul_le_mul_of_nonneg_left ((optimum_shift S hn).1 v hv)
    (show 0 ≤ (480/(10:ℝ)^8) by norm_num)
  refine div_le_div_of_nonneg_right (le_trans (add_le_add le_rfl
    ((Int.floor_le _).trans h0)) ?_) (by norm_num)
  unfold dispCost count
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun _ _ => by ring))

theorem knot_error (x : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : |err x t| < 1 := by
  unfold err knot
  exact abs_lt.mpr ⟨by linarith only [Int.lt_floor_add_one (x+t),ht.1],
    by linarith only [Int.floor_le (x+t),ht.2]⟩

theorem physical (hn : ∀ i ∈ S, 0 ≤ N i) (a : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
    multiplier S N ≤ ∑ j ∈ S, N j/10^11*(1+0.003*(site (⌊a/0.04+t⌋+j)-a)^2) := by
  refine (multiplier_floor hn (knot_error (a/0.04) ht).le).trans (le_of_eq ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [site,Int.cast_add,err,knot];ring

end Wits.Gaussian.Local.Sites
