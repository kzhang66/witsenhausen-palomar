/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockDigits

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

def sec (d f s : ℕ) := s+offset*(offset*d)-2*offset*f
def project (d f : ℕ) :=
  let a := offset*d
  let v := (f-a)+(a-f)
  v*v/d

def totalD (ps : List Head) (t : ℕ) := lev ps t 0
def totalE (ps : List Head) (t : ℕ) := sec (lev ps t 0) (lev ps t 1) (lev ps t 2)
def totalP (ps : List Head) (t : ℕ) := project (lev ps t 0) (lev ps t 1)
def portion (v : ℕ → ℕ) (t b : ℕ) := ∑ k ∈ Finset.range b, v (t+k)

theorem portion_head (v : ℕ → ℕ) (t b : ℕ) :
    portion v t (b+1) = v t + portion v (t+1) b := by
  unfold portion
  rw [Finset.sum_range_succ',add_zero,add_comm]
  refine congrArg (fun a : ℕ => v t+a) ?_
  exact Finset.sum_congr rfl fun j _ => by rw [show t+(j+1)=t+1+j by omega]

theorem portion_join (v : ℕ → ℕ) (t b n : ℕ) :
    portion v t (b+n) = portion v t b + portion v (t+b) n := by
  unfold portion
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

theorem receipt_tail (b z : ℕ) : (unpack b z).2.2.2 = z / radix^b := by
  induction b generalizing z with
  | zero => simp [unpack]
  | succ n ih =>
    simp only [unpack,ih,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,pow_succ' radix]
    rfl

theorem passes {d f s : ℕ} (h : unpack b z = (d,s,f,0)) : z < invalid b := by
  have hh := receipt_tail b z
  rw [h] at hh
  change 0 = z / radix^b at hh
  have he : invalid b = radix^b := by rw [invalid,shift_cell,one_mul]
  rw [he]
  exact (Nat.div_eq_zero_iff.mp hh.symm).resolve_left (pow_pos pos_radix b).ne'

theorem next_digits (hg : Well ps) (hl : ps.length ≤ 864) (t n : ℕ) :
    let z := coded ps t (n+1)
    z % 2^240 = lev ps t 0 ∧ (z >>> 240) % 2^480 = lev ps t 1 ∧ (z >>> 720) % 2^720 = lev ps t 2 := by
  obtain ⟨ha,hb,hc⟩ := no_carry hg hl t
  apply pieces_digit (r:=coded ps (t+1) n) ha hb hc
  rw [coded_tail,digit,radix_eq]
  ring

end Wits.Gaussian.Reference.Rule.Block
