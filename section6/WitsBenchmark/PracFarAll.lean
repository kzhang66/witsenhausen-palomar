/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWFarRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem chunk_iff {s : ℕ} {f : ℕ → Bool} :
    chunk f s n = true ↔ ∀ i, s ≤ i → i < s+n → f i = true := by
  simp only [chunk,List.all_eq_true,List.mem_range]
  constructor
  · intro h i hi hi'
    have hh := h (i-s) (by omega)
    rwa [Nat.add_sub_of_le hi] at hh
  intro h i hi
  exact h _ (by omega) (by omega)

theorem fuse {s : ℕ} {f : ℕ → Bool} (hl : chunk f s m = true) (hr : chunk f (s+m) n = true) :
    chunk f s (m+n) = true := by
  rw [chunk_iff] at *
  intro i hi hu
  by_cases hh : i < s+m
  · exact hl i hi hh
  exact hr i (by omega) (by omega)

theorem all_bend : chunk bendOk 0 36 = true :=
  (fuse (s:=0) (m:=18) (n:=18) (f:=bendOk)
    (fuse (s:=0) (m:=9) (n:=9) (f:=bendOk)
    (fuse (s:=0) (m:=3) (n:=6) (f:=bendOk)
    block0 (fuse (s:=3) (m:=3) (n:=3) (f:=bendOk)
    block1 block2)) (fuse (s:=9) (m:=3) (n:=6) (f:=bendOk)
    block3 (fuse (s:=12) (m:=3) (n:=3) (f:=bendOk)
    block4 block5))) (fuse (s:=18) (m:=9) (n:=9) (f:=bendOk)
    (fuse (s:=18) (m:=3) (n:=6) (f:=bendOk)
    block6 (fuse (s:=21) (m:=3) (n:=3) (f:=bendOk)
    block7 block8)) (fuse (s:=27) (m:=3) (n:=6) (f:=bendOk)
    block9 (fuse (s:=30) (m:=3) (n:=3) (f:=bendOk)
    block10 block11))))

theorem all_risk : chunk riskPass 36 66 = true :=
  (fuse (s:=36) (m:=33) (n:=33) (f:=riskPass)
    (fuse (s:=36) (m:=15) (n:=18) (f:=riskPass)
    (fuse (s:=36) (m:=6) (n:=9) (f:=riskPass)
    (fuse (s:=36) (m:=3) (n:=3) (f:=riskPass)
    block12 block13) (fuse (s:=42) (m:=3) (n:=6) (f:=riskPass)
    block14 (fuse (s:=45) (m:=3) (n:=3) (f:=riskPass)
    block15 block16))) (fuse (s:=51) (m:=9) (n:=9) (f:=riskPass)
    (fuse (s:=51) (m:=3) (n:=6) (f:=riskPass)
    block17 (fuse (s:=54) (m:=3) (n:=3) (f:=riskPass)
    block18 block19)) (fuse (s:=60) (m:=3) (n:=6) (f:=riskPass)
    block20 (fuse (s:=63) (m:=3) (n:=3) (f:=riskPass)
    block21 block22)))) (fuse (s:=69) (m:=15) (n:=18) (f:=riskPass)
    (fuse (s:=69) (m:=6) (n:=9) (f:=riskPass)
    (fuse (s:=69) (m:=3) (n:=3) (f:=riskPass)
    block23 block24) (fuse (s:=75) (m:=3) (n:=6) (f:=riskPass)
    block25 (fuse (s:=78) (m:=3) (n:=3) (f:=riskPass)
    block26 block27))) (fuse (s:=84) (m:=9) (n:=9) (f:=riskPass)
    (fuse (s:=84) (m:=3) (n:=6) (f:=riskPass)
    block28 (fuse (s:=87) (m:=3) (n:=3) (f:=riskPass)
    block29 block30)) (fuse (s:=93) (m:=3) (n:=6) (f:=riskPass)
    block31 (fuse (s:=96) (m:=3) (n:=3) (f:=riskPass)
    block32 block33)))))

theorem pass_bend (hi : i < 36) :
    4031600000*scale < tabSum (bendCell i) 320 ∧ ∀ n < 320, 0 ≤ gain i n := by
  have hh := chunk_iff.mp all_bend i (by omega) hi
  simpa only [bendOk,bendPass,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] using hh

theorem pass_risk (hi : 36 ≤ i) (hu : i < 102) :
    riskTarget i < tabSum (riskCell i) 320 :=
  of_decide_eq_true (chunk_iff.mp all_risk i hi hu)

end Wits.Gaussian.Local.Low.Far
