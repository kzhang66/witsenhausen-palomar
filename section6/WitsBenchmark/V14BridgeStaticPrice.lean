/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeStaticCosine_M
public import WitsBenchmark.V14BridgeSeriesDrift

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open Parameters Search Reference
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

namespace Ledger

theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]

theorem scale_eq (a : ℤ) (p : ZP) (j : ℕ) (x : ℝ) :
    realT j (scale a p) x = (a:ℝ) * realT j p x := by
  induction p generalizing j with
  | nil => simp [realT,scale]
  | cons c p ih =>
    rw [show scale a (c::p) = (a*c)::scale a p by rfl,realT,realT,ih,Int.cast_mul]
    ring

theorem ref_series (p : ZP) (j : ℕ) (hx : |x| ≤ 1) :
    realT j p x = (unit:ℝ) * Reference.cheb j (p.map fun z : ℤ => (z:ℝ)/unit) x := by
  induction p generalizing j with
  | nil => simp [realT,Reference.cheb]
  | cons c p ih =>
    rw [List.map_cons,realT,Reference.cheb,ih,basis (abs_le.mp hx)]
    have := unit_pos
    field_simp

theorem phase_series (n m : ℕ) (p : Fin n → ℤ) (x : ℝ) :
    realT m (List.ofFn p) x = ∑ j, (p j:ℝ) * cheb (m+j.val) x := by
  induction n generalizing m with
  | zero => simp [realT]
  | succ n ih =>
    rw [List.ofFn_succ,realT,Fin.sum_univ_succ,ih]
    simp only [Function.comp_apply,Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show m+1+j.val=m+(j.val+1) by omega]

theorem anchor_series (i : Fin 13) (y : ℝ) :
    realT 0 (cs i) y = (unit:ℝ) * cellSeries pinned i y := by
  rw [cs,scale_eq,(same_numbers i).2.2,phase_series,cellSeries,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.zero_add,phaseVar,sub_self,zero_div,series_zero]
  have h : (unit:ℝ)=(widen:ℝ)*arcScale := by norm_num [unit,widen,arcScale]
  rw [h]
  have := arith_scale
  field_simp

theorem scaled_end (i : Fin 13) :
    (widen:ℝ)*(literal i).1 = (unit:ℝ)*phaseCut pinned i.castSucc ∧
    (widen:ℝ)*(literal i).2.1 = (unit:ℝ)*phaseCut pinned i.succ := by
  rw [(same_numbers i).1,(same_numbers i).2.1,switch_zero,switch_zero,cutRef,cutRef]
  have h : (unit:ℝ)=(widen:ℝ)*arcScale := by norm_num [unit,widen,arcScale]
  rw [h]
  have := arith_scale
  constructor <;> field_simp <;> ring

theorem coordinate (s : Bool) (j : Fin 7)
    (hx : (sign s:ℝ)*u=x)
    (hz : ((sourceCard j).2.1-(sourceCard j).1:ℝ)*z =
      2*(unit:ℝ)*u-(sourceCard j).1-(sourceCard j).2.1) :
    (D (serial s j):ℝ) * localZ pinned (serial s j) x = (A s j:ℝ) + (B' s j:ℝ)*z := by
  let i := serial s j
  have hh : (D i:ℝ) = unit * phaseLength pinned i := by
    rw [D,Int.cast_mul,Int.cast_sub,mul_sub,(scaled_end i).1,(scaled_end i).2,phaseLength,mul_sub]
  have hp : 0 < phaseLength pinned i := lt_of_lt_of_le (by norm_num : (0:ℝ) < 6.57) (phase_width (θ:=pinned) (by norm_num) i)
  change (D i:ℝ)*localZ pinned i x = _
  rw [hh,localZ,mul_sub,←mul_div_assoc]
  rw [show (unit:ℝ)*phaseLength pinned i * (2*(x-phaseCut pinned i.castSucc)) /
      phaseLength pinned i = unit * (2*(x-phaseCut pinned i.castSucc)) by field_simp]
  rw [phaseLength,A,B']
  push_cast
  rw [mul_add (widen:ℝ),(scaled_end i).1,(scaled_end i).2,← hx]
  linear_combination -(sign s:ℝ)*hz

theorem fine_estimate (s : Bool) (j : Fin 7)
    (hx : (sign s:ℝ)*u=x)
    (hz : ((sourceCard j).2.1-(sourceCard j).1:ℝ)*z =
      2*(unit:ℝ)*u-(sourceCard j).1-(sourceCard j).2.1) (hb : |z| ≤ 1) :
    |realSignal pinned (serial s j) x -
      (sign s:ℝ)*Reference.cheb 0 (convertCard (sourceCard j)).2.2 z| ≤ (fineTicks j:ℝ)/10^13 := by
  let i := serial s j
  have h : (0:ℝ)< D i := by exact_mod_cast (ledger_sizes i).1
  let p := polynomial s j
  have hr : 2^p.length * ((D i:ℝ)^10 * |realT 0 (cs i) (localZ pinned i x)-realT 0 (rs s j) z|) ≤
      (modSum (fourier p):ℝ) := by
    apply le_trans _ (sharp_ev p hb)
    apply le_of_eq
    congr 1
    change _ = |ev (plus (sumT (A s j) (B' s j) (D i) 10 0 (cs i))
      (scale (-(D i^10)) (sumT 0 1 1 20 0 (rs s j)))) z|
    rw [ev_plus,ev_scale,sum_value (coordinate s j hx hz) _ (by
      rw [(ledger_sizes i).2]),
      sum_value (A:=0) (B:=1) (D:=1) (y:=z) (by simp) (rs s j)
        (by rw [(input_sizes s j).1])]
    simp only [Int.cast_one,Int.cast_neg,Int.cast_pow,one_pow,one_mul,neg_mul,←sub_eq_add_neg,
      ←mul_sub,abs_mul,abs_of_pos (pow_pos h _)]
    change _ = |(D i:ℝ)^10*realT 0 (cs i) (localZ pinned i x) - (D i:ℝ)^10*realT 0 (rs s j) z|
    rw [←mul_sub,abs_mul,abs_of_pos (pow_pos h _)]
  have he : (modSum (fourier p):ℝ)*10^13 ≤
      2^p.length*(D i:ℝ)^10 * unit * (fineTicks j:ℝ) := by
    have hl := cosine_cards s j
    rw [fineTest] at hl
    have hl' := of_decide_eq_true hl
    exact_mod_cast hl'
  have eq : realT 0 (rs s j) z =
      (unit:ℝ)*((sign s:ℝ)*Reference.cheb 0 (convertCard (sourceCard j)).2.2 z) := by
    rw [rs,scale_eq,ref_series _ _ hb,mul_left_comm]
    simp only [convertCard]
  rw [anchor_series,eq,←mul_sub,abs_mul,abs_of_pos unit_pos,←mul_assoc,
    ←mul_assoc] at hr
  have hp := mul_pos (mul_pos (show (0:ℝ)<2^p.length by positivity) (pow_pos h 10)) unit_pos
  apply le_of_mul_le_mul_left _ hp
  exact hr.trans (by rw [←mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<10^13)];exact he)

theorem fine_branch (s : Bool) (j : Fin 7)
    (hx : (sign s:ℝ)*u=x) (hu : u ∈ Icc (sourcePiece j).1 (sourcePiece j).2.1) :
    |realSignal pinned (serial s j) x - (sign s:ℝ)*branch (sourcePiece j) u| ≤
      (fineTicks j:ℝ)/10^13 := by
  let c := sourceCard j
  let z := (2*u-(convertCard c).1-(convertCard c).2.1)/((convertCard c).2.1-(convertCard c).1)
  have hp : (c.1:ℝ) < c.2.1 := by exact_mod_cast (input_sizes s j).2
  have ht : (convertCard c).1 < (convertCard c).2.1 :=
    div_lt_div_of_pos_right hp unit_pos
  rw [←input_eq] at hu ⊢
  have hb : |z| ≤ 1 := by
    rw [abs_le]
    unfold z
    rw [le_div_iff₀ (sub_pos.mpr ht),div_le_iff₀ (sub_pos.mpr ht)]
    constructor <;> linarith only [hu.1,hu.2]
  have hz : ((c.2.1:ℝ)-c.1)*z = 2*(unit:ℝ)*u-c.1-c.2.1 := by
    have he := (div_eq_iff (sub_pos.mpr ht).ne').mp (show
      (2*u-(convertCard c).1-(convertCard c).2.1)/((convertCard c).2.1-(convertCard c).1) = z from rfl)
    change 2*u-c.1/(unit:ℝ)-c.2.1/(unit:ℝ) = z*(c.2.1/(unit:ℝ)-c.1/(unit:ℝ)) at he
    have := unit_pos
    field_simp at he
    linarith only [he]
  exact fine_estimate s j hx hz hb


end Ledger
end Wits.Gaussian.V14.Inward.Arc
