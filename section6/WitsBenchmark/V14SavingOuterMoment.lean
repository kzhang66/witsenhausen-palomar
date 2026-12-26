/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterPrior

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


theorem identity (u v x : ℝ) :
    (u-v)*φ v (u+x) = bell x * Trace.term u x 0 v := by
  rw [Trace.term,sub_zero,bell,φ,normalize,normalize]
  have h := (Wpos x 0).ne'
  field_simp

theorem deficit_moment (ht : T ∈ p.canonical) (hr : r ≤ t) (y : ℝ) :
    T r*(∫ x, piece T t (T r+y) x ∂p.source) -
        (∫ x, T x*piece T t (T r+y) x ∂p.source) ≤
      bell y * (tail p r * Trace.U p.source (Iic r) T (T r) y) := by
  have hi := (piece_int ht.1.sig p t (T r+y)).const_mul (T r)
  have hj := weighted_signal ht t (T r+y)
  have hk := ((term_formula (μ:=p.source) ht.1.sig (T r) y 0).1.const_mul
    (bell y)).indicator (measurableSet_Iic (a:=r))
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  rw [← raw_integral ht.1.sig,← integral_const_mul,← integral_const_mul,← integral_sub hi hj,
    ← integral_indicator measurableSet_Iic]
  apply integral_mono (hi.sub hj) hk
  intro x
  rw [Pi.sub_apply,← sub_mul]
  by_cases hx : x ∈ Iic r
  · rw [indicator_of_mem hx,piece,indicator_of_mem (show x ∈ Iic t from le_trans hx hr)]
    exact (identity _ _ _).le
  rw [indicator_of_notMem hx]
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hm (le_of_lt (not_le.mp hx)))) (piece_nn _ _ _ _)

theorem U_decay (ht : T ∈ p.canonical) (hj : 4.2 ≤ T r-leftSignal T r)
    (hr : R (p.fit T) (T r) ≤ 0.24) (hy : 1.5 ≤ y) (hz : y ≤ z) :
    Trace.U p.source (Iic r) T (T r) z ≤ 3.3 * exp (-(4.2*(1.45+y))) := by
  have h₁ := (switch_order (Saving.pair ht) ((Remote.canonical_policy ht).opt r) hj).1
  have h₂ := (Saving.left_input (p:=p) ht.1.sig h₁).2
  obtain ⟨ha,hb⟩ := Saving.split_mass p r
  have hd := Trace.decay ha hb ht.1.sig h₂ (by norm_num)
    (show -1.45 ≤ z by linarith)
  exact hd.trans (mul_le_mul (F_control ht hj hr).2.le (exp_le_exp.mpr (by linarith))
    (exp_pos _).le (by norm_num))


end Wits.Gaussian.V14.Geo.OuterTrial
