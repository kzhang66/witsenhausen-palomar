/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockChunk_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

def stream (dir : Bool) (b n i : ℕ) :=
  if dir then loadF i (b-n) n else loadB i n

theorem stream_zero (b n : ℕ) (dir : Bool) : stream dir b n 0 = 0 := by
  simp [stream,loadF_zero,loadB_zero]

theorem chunk_exact (h : Clean i) (hn : n ≤ b) (dir : Bool) :
    (if i = 0 then 0 else chunk dir b n (i%2^226) (i >>> 226) 0)
       = walk i n + pairB * stream dir b n i := by
  by_cases hh : i=0
  · simp [hh,stream_zero,walk_none]
  rw [if_neg hh,Nat.shiftRight_eq_div_pow]
  change chunk dir b n (low i) (high i) 0 = _
  cases dir
  · rw [chunk_backward (low_bound _) (high_bound h.1),unpack_edge h]
    simp only [stream,Bool.false_eq_true,if_false,zero_mul,zero_add]
  rw [chunk_forward (low_bound _) (high_bound h.1) hn,unpack_edge h]
  simp only [stream,if_true,zero_add]

theorem sweep_formula (h : Clean i) (hn : n ≤ b) (dir : Bool) (z : ℕ) :
    sweep dir b n i z = if walk i n = z then stream dir b n i else invalid b := by
  unfold sweep
  simp only [chunk_exact h hn dir,split_low (walk_safe h.1 n),split_high (walk_safe h.1 n)]

theorem sweep_result (h : Clean i) (hn : n ≤ b) (hs : sweep dir b n i z < invalid b) :
    z = walk i n ∧ sweep dir b n i z = stream dir b n i := by
  rw [sweep_formula h hn] at hs ⊢
  split_ifs at hs ⊢ with he
  · exact ⟨he.symm,rfl⟩
  exact (lt_irrefl _ hs).elim

theorem forward (h : Clean i) (hn : n ≤ b) (hs : sweep true b n i z < invalid b) :
    z = walk i n ∧ sweep true b n i z = loadF i (b-n) n := sweep_result h hn hs

theorem backward (h : Clean i) (hn : n ≤ b) (hs : sweep false b n i z < invalid b) :
    z = walk i n ∧ sweep false b n i z = loadB i n := sweep_result h hn hs

end Wits.Gaussian.Reference.Rule.Block
