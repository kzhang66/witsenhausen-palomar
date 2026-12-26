/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockMom

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

variable {ps : List Head}

theorem combine_lt (ha : a < x) (hd : d < y) : a + x*d < x*y := by
  calc
    _ < x+x*d := Nat.add_lt_add_right ha _
    _ = x*(d+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hd

theorem radix_eq : radix = 2^240*(2^480*2^720) := by decide +kernel

theorem digit_lt (hg : Well ps) (hl : ps.length ≤ 864) (j : ℕ) : digit ps j < radix := by
  obtain ⟨ha,hb,hc⟩ := no_carry hg hl j
  rw [radix_eq]
  exact combine_lt ha (combine_lt hb hc)

theorem coded_tail (ps : List Head) (t n : ℕ) :
    coded ps t (n+1) = digit ps t + radix*coded ps (t+1) n := by
  unfold coded
  rw [Finset.sum_range_succ',Finset.mul_sum,pow_zero,mul_one,add_zero,add_comm]
  refine congrArg (fun z : ℕ => digit ps t + z) ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [show t+(j+1)=t+1+j by omega,pow_succ]
  ring

theorem cut_tail (hg : Well ps) (hl : ps.length ≤ 864) (t n : ℕ) :
    coded ps t (n+1) >>> 1440 = coded ps (t+1) n := by
  rw [Nat.shiftRight_eq_div_pow,coded_tail]
  change (digit ps t+radix*coded ps (t+1) n)/radix = _
  rw [Nat.add_mul_div_left _ _ pos_radix,Nat.div_eq_of_lt (digit_lt hg hl _),zero_add]

theorem pieces_digit (ha : a < 2^240) (hd : d < 2^480) (he : e < 2^720)
    (hz : z=a+2^240*(d+2^480*(e+2^720*r))) :
    z % 2^240 = a ∧ (z >>> 240) % 2^480 = d ∧ (z >>> 720) % 2^720 = e := by
  have hx := Nat.add_mul_div_left a (d+2^480*(e+2^720*r)) (by decide +kernel : 0 < 2^240)
  have hy := Nat.add_mul_div_left d (e+2^720*r) (by decide +kernel : 0 < 2^480)
  rw [Nat.div_eq_of_lt ha,zero_add] at hx
  rw [Nat.div_eq_of_lt hd,zero_add] at hy
  have hz' (y : ℕ) : y / 2^720 = y / 2^240 / 2^480 := by
    rw [Nat.div_div_eq_div_mul,show (2:ℕ)^720=2^240*2^480 by decide +kernel]
  rw [hz,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
    Nat.shiftRight_eq_div_pow,hx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd,Nat.shiftRight_eq_div_pow,
    hz',hx,hy,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he]
  trivial

end Wits.Gaussian.Reference.Rule.Block
