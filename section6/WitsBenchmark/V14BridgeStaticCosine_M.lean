/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14BridgeStaticData

@[expose] public section

/-! ### V14BridgeStaticCosine -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open Parameters Search Reference
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

namespace Ledger

def trig : ZP → ℝ → ℝ → ℝ
  | [],_,_ => 0
  | a::p,j,t => (a:ℝ)*Real.cos (j*t) + trig p (j+1) t
def delay : ℕ → ZP → ZP
  | 0,p => p
  | n+1,p => 0::delay n p
def fourier : ZP → ZP
  | [] => []
  | a::p =>
    let q := fourier p
    plus (delay (p.length+1) [a*2^(p.length+1)]) (plus q (0::0::q))

theorem trig_sum (p q : ZP) (j t : ℝ) :
    trig (plus p q) j t = trig p j t + trig q j t := by
  induction p generalizing j q with
  | nil => simp [trig,plus]
  | cons a p ih =>
    cases q with
    | nil => simp [trig,plus]
    | cons b q => rw [plus,trig,trig,trig,Int.cast_add,ih];ring

theorem trig_delay (n : ℕ) (p : ZP) (j t : ℝ) :
    trig (delay n p) j t = trig p (j+n) t := by
  induction n generalizing j with
  | zero => simp [delay]
  | succ n ih =>
    rw [delay,trig,ih,Int.cast_zero,zero_mul,zero_add,Nat.cast_succ];ring_nf

theorem trig_adjacent (p : ZP) (j t : ℝ) :
    trig p j t + trig p (j+1+1) t = 2 * Real.cos t * trig p (j+1) t := by
  induction p generalizing j with
  | nil => simp [trig]
  | cons b p ih =>
    rw [trig,trig,trig,mul_add]
    have he : Real.cos (j*t) + Real.cos ((j+1+1)*t) =
        2*Real.cos t*Real.cos ((j+1)*t) := by
      rw [show j*t = (j+1)*t-t by ring,show (j+1+1)*t = (j+1)*t+t by ring,
        Real.cos_sub,Real.cos_add];ring
    linear_combination (b:ℝ)*he+ih (j+1)

theorem trig_value (p : ZP) (t : ℝ) :
    trig (fourier p) (-(p.length:ℝ)) t = 2^p.length * ev p (Real.cos t) := by
  induction p with
  | nil => simp [fourier,trig,ev]
  | cons a p ih =>
    rw [fourier,trig_sum,trig_delay,trig_sum]
    simp only [List.length_cons,trig,Int.cast_zero,zero_mul,zero_add,neg_add_cancel,Real.cos_zero,
      mul_one,add_zero,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    rw [trig_adjacent,Nat.cast_succ,show -((p.length:ℝ)+1)+1= -(p.length:ℝ) by ring,ih,ev,pow_succ]
    ring

theorem trig_bound (p : ZP) (j t : ℝ) : |trig p j t| ≤ modSum p := by
  induction p generalizing j with
  | nil => simp [trig,modSum]
  | cons a p ih =>
    rw [trig,modSum,Nat.cast_add,Nat.cast_natAbs,Int.cast_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (ih _)

theorem sharp_ev (p : ZP) (hx : |x| ≤ 1) :
    2^p.length * |ev p x| ≤ (modSum (fourier p):ℝ) := by
  have ht := trig_bound (fourier p) (-(p.length:ℝ)) (Real.arccos x)
  rwa [trig_value,Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2,abs_mul,
    abs_of_pos (by positivity : (0:ℝ)<2^p.length)] at ht

def polynomial (s : Bool) (j : Fin 7) :=
  let i := serial s j
  plus (sumT (A s j) (B' s j) (D i) 10 0 (cs i))
    (scale (-(D i^10)) (sumT 0 1 1 20 0 (rs s j)))
def fineTicks (j : Fin 7) : ℤ := if j.val=6 then 700000 else 3
def fineTest (s : Bool) (j : Fin 7) :=
  let p := polynomial s j
  decide ((modSum (fourier p):ℤ)*10^13 ≤
    2^p.length*D (serial s j)^10 * unit * fineTicks j)
set_option maxHeartbeats 180000000
set_option maxRecDepth 60000
theorem cosine_cards : ∀ (s : Bool) (j : Fin 7), fineTest s j = true := by decide +kernel


end Ledger
end Wits.Gaussian.V14.Inward.Arc
end
end

/-! ### V14BridgeStaticInput -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open Parameters Search Reference
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

namespace Ledger

set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
theorem input_eq (j : Fin 7) : convertCard (sourceCard j) = sourcePiece j := by
  fin_cases j <;>
    norm_num [convertCard,sourceCard,sourcePiece,pc0,pc1,pc2,pc3,pc4,pc5,pc6,
      Matrix.cons_val,unit,List.map]


end Ledger
end Wits.Gaussian.V14.Inward.Arc
end
end
