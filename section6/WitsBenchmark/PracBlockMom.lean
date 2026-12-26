/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockMany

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
def lev (ps : List Head) (j k : ℕ) :=
  (ps.map fun p => atCol p j * p.2.1 ^ k).sum
def digit (ps : List Head) (j : ℕ) :=
  lev ps j 0 + 2^240 * (lev ps j 1 + 2^480 * lev ps j 2)
def coded (ps : List Head) (t b : ℕ) :=
  ∑ j ∈ Finset.range b, digit ps (t+j)*radix^j

theorem lev_step (h : Head) (ps : List Head) (j k : ℕ) :
    lev (h::ps) j k = atCol h j*h.2.1^k + lev ps j k := by
  simp only [lev,List.map_cons,List.sum_cons]

theorem digit_step (h : Head) (ps : List Head) (j : ℕ) :
    digit (h::ps) j = atCol h j * encode h.2.1 + digit ps j := by
  unfold encode
  simp only [digit,lev_step,Nat.shiftLeft_eq]
  ring

theorem encode_linear (ps : List Head) (t b : ℕ) : packet ps t b = coded ps t b := by
  induction ps with
  | nil => simp [packet,coded,digit,lev]
  | cons p ps ih =>
    have he : packet (p::ps) t b = intervalCode p t b * encode p.2.1 + packet ps t b := by
      simp only [packet,List.map_cons,List.sum_cons]
    rw [he,ih]
    simp only [coded,digit_step,add_mul,Finset.sum_add_distrib,intervalCode,Finset.sum_mul]
    refine congrArg (fun z : ℕ => z + coded ps t b) ?_
    exact Finset.sum_congr rfl fun j _ => by ring

theorem lev_bound (hg : Well ps) (j k : ℕ) :
    lev ps j k ≤ ps.length*(unitB*(2^234)^k) := by
  induction ps with
  | nil => simp [lev]
  | cons p ps ih =>
    rw [lev_step,List.length_cons,add_mul,one_mul,add_comm (ps.length*_)]
    exact Nat.add_le_add (Nat.mul_le_mul (col_small _ _).le
      (Nat.pow_le_pow_left (hg p List.mem_cons_self).1.le _))
      (ih fun q h => hg q (List.mem_cons_of_mem _ h))

theorem no_carry (hg : Well ps) (hl : ps.length ≤ 864) (j : ℕ) :
    lev ps j 0 < 2^240 ∧ lev ps j 1 < 2^480 ∧ lev ps j 2 < 2^720 := by
  have h (k : ℕ) := (lev_bound hg j k).trans (Nat.mul_le_mul_right _ hl)
  exact ⟨(h 0).trans_lt (by decide +kernel),(h 1).trans_lt (by decide +kernel),
    (h 2).trans_lt (by decide +kernel)⟩

end Wits.Gaussian.Reference.Rule.Block
