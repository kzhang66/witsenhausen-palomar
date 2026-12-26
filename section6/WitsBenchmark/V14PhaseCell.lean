/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseArc

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def sum11 (i : Fin 13) (w : Fin 157 → ℤ) (v : ℕ → ℤ) (d : ℤ) :=
  (List.ofFn fun k : Fin 11 => w (modeIndex i k) * v k.val * d^(10-k.val)).sum
def cellD (d : ℤ) := d^10*scale7
def signal7 (n : Fin 7) (i : Fin 13) (x d : ℤ) :=
  sum11 i (value7 n) (ct x d) d
def moving7 (n : Fin 7) (i : Fin 13) (x d : ℤ) :=
  sum11 i (speed7 n) (ct x d) d
def slope7 (n : Fin 7) (i : Fin 13) (x d : ℤ) :=
  sum11 i (value7 n) (cd x d) d

theorem double_cast (i : Fin 13) {w : Fin 157 → ℤ} {v : ℕ → ℤ}
    {g h : ℕ → ℂ} {d : ℤ} (hd : 0 < d)
    (hw : ∀ b, phaseOp (atIndex (arcColumns b)) g = (w b:ℂ)/scale7)
    (hv : ∀ k, (v k:ℂ) = h k * (d:ℂ)^k) :
    doubleOp i g h = (sum11 i w v d:ℂ)/cellD d := by
  have hs : (scale7:ℂ) ≠ 0 := by exact_mod_cast scale7_pos.ne'
  have ha : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [doubleOp,sum11,List.sum_ofFn,cellD]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,indexU,coeffRow,hw,hv]
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ ha) hs),Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (d:ℂ)^10 = (d:ℂ)^k.val*d^(10-k.val) by
    rw [← pow_add,show k.val+(10-k.val) = 10 by omega]]
  field_simp

theorem phase_value7 (n : Fin 7) (b : Fin 157) :
    phaseOp (atIndex (arcColumns b)) (phaseT (τ7 n)) = (value7 n b:ℂ)/scale7 := by
  rw [original_extension,value_cast]
  push_cast
  rfl

theorem phase_speed7 (n : Fin 7) (b : Fin 157) :
    phaseOp (atIndex (arcColumns b)) (phaseD (τ7 n)) = (speed7 n b:ℂ)/scale7 := by
  rw [speed_cast]
  push_cast
  rfl

theorem real_ct (x d : ℤ) (hd : 0 < d) (k : ℕ) :
    (ct x d k:ℂ) = rowT (↑(x/(d:ℝ))) k * (d:ℂ)^k := by
  rw [rowT,Treal,← Complex.ofReal_intCast,ct_eq _ _ hd]
  push_cast
  rfl

theorem real_cd (x d : ℤ) (hd : 0 < d) (k : ℕ) :
    (cd x d k:ℂ) = rowD (↑(x/(d:ℝ))) k * (d:ℂ)^k := by
  rw [cd_eq _ _ hd,Complex.ofReal_intCast d,rowD]

theorem series_cast (n : Fin 7) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    cellSeries (τ7 n) i (x/(d:ℝ)) = (signal7 n i x d:ℝ)/cellD d := by
  apply Complex.ofReal_injective
  rw [← profile_extension]
  rw [signalDisk,double_cast i hd (phase_value7 n) (real_ct x d hd),
      Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_intCast]
  rfl

theorem moving_cast (n : Fin 7) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    argD (τ7 n) i (x/(d:ℝ)) = (moving7 n i x d:ℝ)/cellD d := by
  rw [argD,velocityDisk,double_cast i hd (phase_speed7 n) (real_ct x d hd)]
  rw [← Complex.ofReal_intCast,← Complex.ofReal_intCast (cellD d),
    ← Complex.ofReal_div,Complex.ofReal_re]
  rfl

theorem slope_cast (n : Fin 7) (i : Fin 13) (x d : ℤ) (hd : 0 < d) :
    argZ (τ7 n) i (x/(d:ℝ)) = (slope7 n i x d:ℝ)/cellD d := by
  rw [argZ,slopeDisk,double_cast i hd (phase_value7 n) (real_cd x d hd)]
  rw [← Complex.ofReal_intCast,← Complex.ofReal_intCast (cellD d),
    ← Complex.ofReal_div,Complex.ofReal_re]
  rfl

end Wits.Gaussian.V14.Phase
