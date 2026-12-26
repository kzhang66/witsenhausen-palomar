/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhasePoly

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def blend (i : Fin 157) (v : ℕ → ℤ) : ℤ :=
  ((List.range 5).map fun k => atIndex (arcColumns i) k * v k * den7^(4-k)).sum
def value7 (n : Fin 7) (i : Fin 157) := blend i (ct (ax7 n) den7)
def speed7 (n : Fin 7) (i : Fin 157) := blend i (cd (ax7 n) den7) * 250

theorem range_sum (f : ℕ → ℤ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ,ih,Finset.sum_range_succ]

theorem blend_eq (i : Fin 157) (v : ℕ → ℤ) :
    blend i v = ∑ k ∈ Finset.range 5, atIndex (arcColumns i) k * v k * den7^(4-k) :=
  range_sum _ _

theorem value_cast (n : Fin 7) (i : Fin 157) :
    arcSeries (arcColumns i) (phaseVar (τ7 n)) = (value7 n i:ℝ)/scale7 := by
  rw [arcSeries,take5 i,value7,blend_eq,index7,scale7]
  push_cast
  have hs : 0 < (den7:ℝ) := by exact_mod_cast den7_pos
  rw [div_mul_eq_div_div,eq_div_iff (ne_of_gt (by norm_num [arcScale] : (0:ℝ) < arcScale)),
    div_mul_cancel₀ _ (ne_of_gt (by norm_num [arcScale] : (0:ℝ) < arcScale)),
    eq_div_iff (by positivity),Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [ct_eq _ _ den7_pos]
  rw [show (den7:ℝ)^4 = (den7:ℝ)^k*den7^(4-k) by
    rw [← pow_add,show k+(4-k) = 4 by omega]]
  ring

theorem speed_cast (n : Fin 7) (i : Fin 157) :
    phaseOp (atIndex (arcColumns i)) (phaseD (τ7 n)) =
        ((speed7 n i:ℝ)/scale7:ℝ) := by
  have he : sArg (τ7 n) = (((ax7 n:ℝ)/den7:ℝ):ℂ) := by
    rw [← index7,sArg,phaseVar]
    push_cast
    rfl
  rw [phaseOp,take5 i,speed7,blend_eq,scale7]
  push_cast
  have hd : (den7:ℂ) ≠ 0 := by norm_num [den7]
  have ha : (arcScale:ℂ) ≠ 0 := by norm_num [arcScale]
  rw [div_mul_eq_div_div,div_left_inj' ha,eq_div_iff (pow_ne_zero _ hd),Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hc := cd_eq (ax7 n) den7 den7_pos k
  rw [Complex.ofReal_intCast den7] at hc
  rw [phaseD,he,hc]
  rw [show (den7:ℂ)^4 = (den7:ℂ)^k*den7^(4-k) by
    rw [← pow_add,show k+(4-k) = 4 by omega]]
  ring

end Wits.Gaussian.V14.Phase
