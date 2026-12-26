/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterPress
public import WitsBenchmark.V14Bounds_T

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


variable {i j k : ℕ} {F : ℝ → ℝ} {B' : ℝ} {w : ℕ → ℝ}

def edge (i : ℕ) := -((i:ℝ)/100)
def rectangles (i n : ℕ) (w : ℕ → ℝ) :=
  ∑ j ∈ Finset.range n, w (i+j)/100

theorem edge_order (i j : ℕ) (h : i ≤ j) : edge j ≤ edge i := by
  have hh : (i:ℝ) ≤ j := by exact_mod_cast h
  unfold edge
  linarith only [hh]

theorem edge_step (i : ℕ) : edge (i+1) = edge i-0.01 := by
  simp only [edge,Nat.cast_add,Nat.cast_one];ring

theorem lower_sum (i n : ℕ) (hi : IntegrableOn F (Ioc (edge (i+n)) (edge i)))
    (h : ∀ j, i ≤ j → j < i+n → ∀ z ∈ Ioc (edge (j+1)) (edge j), w j ≤ F z) :
    rectangles i n w ≤ ∫ z in Ioc (edge (i+n)) (edge i), F z := by
  induction n with
  | zero => simp [rectangles]
  | succ n ih =>
    let a := edge (i+n+1)
    let b := edge (i+n)
    have he : a=b-0.01 := edge_step _
    have h₁ : a ≤ b := by linarith only [he]
    have h₂ : b ≤ edge i := edge_order _ _ (by omega)
    have hs : IntegrableOn F (Ioc a b) := hi.mono_set (Ioc_subset_Ioc le_rfl h₂)
    have ht : IntegrableOn F (Ioc b (edge i)) := hi.mono_set (Ioc_subset_Ioc h₁ le_rfl)
    have hcell : (∫ _ in Ioc a b, w (i+n)) ≤ ∫ z in Ioc a b, F z :=
      setIntegral_mono_on (integrableOn_const (ne_of_lt (measure_Ioc_lt_top)))
        hs measurableSet_Ioc (h (i+n) (by omega) (by omega))
    rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,
      max_eq_left (sub_nonneg.mpr h₁),he] at hcell
    have hy : w (i+n)/100 ≤ ∫ z in Ioc a b, F z := by
      rw [he];exact le_trans (le_of_eq (by ring)) hcell
    have hd : Disjoint (Ioc a b) (Ioc b (edge i)) := disjoint_left.mpr
      (fun _ hx hy => not_lt_of_ge hx.2 hy.1)
    change rectangles i (n+1) w ≤ ∫ z in Ioc a (edge i), F z
    rw [← Ioc_union_Ioc_eq_Ioc h₁ h₂,setIntegral_union hd measurableSet_Ioc hs ht,
      rectangles,Finset.sum_range_succ,add_comm]
    exact add_le_add hy (ih ht (fun j hj hj' => h j hj (by omega)))

theorem odds_order (hM : 0 < m) (hB : 0 ≤ B') (hz : z ≤ y) :
    baseOdds m B' y ≤ baseOdds m B' z :=
  mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (add_le_add hz le_rfl) (neg_nonpos.mpr hB))) hM.le

theorem phi_edge (hz : z ∈ Ioc (edge (i+1)) (edge i)) :
    bell (-edge (i+1)) ≤ φ 0 z := by
  have hh : edge i ≤ 0 := by unfold edge; exact neg_nonpos.mpr (by positivity)
  rw [bell_neg]
  exact phi_increasing hz.1.le (hz.2.trans hh)

end Wits.Gaussian.V14.Geo.OuterTrial
