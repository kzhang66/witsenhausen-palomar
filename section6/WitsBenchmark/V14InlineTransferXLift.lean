/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterE22Matrix
public import WitsBenchmark.V14InlineTransferStripPrice
public import WitsBenchmark.V14InlineTransferRow

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference Central Outer Outer.Rows Outer.Rows.Thirteen Outer.Local13 Outer.Debit Outer.Debit.Lift13
namespace LiftCost
def row (k : Fin 4) : Fin 13 := ![0,1,11,12] k
def rate (k : Fin 4) : ℤ := ![555,105000000,105000000,555] k
def F (k : Fin 4) := (rate k:ℝ)/10^18
def q (k : Fin 4) (j : Fin 11) := (Outer.Lift.matrix (row k) j:ℝ)/2^105
def pieces (k : Fin 4) (j : Fin 11) : ℤ :=
  Outer.Lift.matrix (row k) j ^ 2 * rate k * 10^17 / (2^210*797*floorD j)+1

theorem rates : F 0 = 5.55e-16 ∧ F 1 = 1.05e-10 ∧ F 2 = 1.05e-10 ∧ F 3 = 5.55e-16 := by
  norm_num [F,show rate 0 = 555 by decide +kernel,show rate 1 = 105000000 by decide +kernel,
    show rate 2 = 105000000 by decide +kernel,show rate 3 = 555 by decide +kernel]
theorem F_pos (k : Fin 4) : 0 < F k := by fin_cases k <;> norm_num [F,rate]
theorem check : ∀ k : Fin 4, (∑ j, pieces k j) ≤ 1600000 ∧ ∀ j,
    0 < floorD j ∧ 0 ≤ pieces k j ∧
    Outer.Lift.matrix (row k) j ^ 2 * rate k * 10^17 ≤
      pieces k j * 2^210 * 797 * floorD j := by decide +kernel

variable {θ : ℝ}
theorem floor_price (hθ : |θ-phase| ≤ 0.003) (j : Fin 11) :
    797*(floorD j:ℝ)/10^28 ≤ dens classical (refcut θ (free j)) := by
  have hf : 0 < (floorD j:ℝ) := by exact_mod_cast ((check 0).2 j).1
  have hh : 0.0797 ≤ dens classical 0 := by
    rw [Local.Numbers.source_density (p:=classical) rfl 0]
    norm_num
    linarith only [normalizer.1]
  refine le_trans ?_ (priced (p:=classical) rfl hθ j)
  unfold massUnit unitsH
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hh hf.le]

theorem cost_entry (hθ : |θ-phase| ≤ 0.003) (k : Fin 4) (j : Fin 11) :
    q k j^2/dens classical (refcut θ (free j))*F k ≤ (pieces k j:ℝ)/10^7 := by
  have hf : 0 < (floorD j:ℝ) := by exact_mod_cast ((check k).2 j).1
  have hh : (Outer.Lift.matrix (row k) j:ℝ)^2*(rate k:ℝ)*10^17 ≤
      (pieces k j:ℝ)*2^210*797*(floorD j:ℝ) := by exact_mod_cast ((check k).2 j).2.2
  refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (sq_nonneg _) (by positivity) (floor_price hθ j)) (F_pos k).le) ?_
  unfold q F
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

theorem weighted (hθ : |θ-phase| ≤ 0.003) (k : Fin 4) :
    (∑ j, q k j^2/dens classical (refcut θ (free j))) ≤ 0.16/F k := by
  rw [le_div_iff₀ (F_pos k),Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun j _ => cost_entry hθ k j) ?_
  rw [← Finset.sum_div,← Int.cast_sum]
  have hh : ((∑ j, pieces k j : ℤ):ℝ) ≤ 1600000 := by exact_mod_cast (check k).1
  linarith only [hh]

theorem apply_q (v : Fin 11 → ℝ) (k : Fin 4) :
    (∑ j, q k j*v j) = Outer.Lift.shift v (row k) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold q
  ring

end LiftCost
end Wits.Gaussian.V14.InlineTransfer
