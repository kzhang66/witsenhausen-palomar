/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoNodeFit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def floorWord (a b c : ℕ) := lowWord a + highWord b + c*ones

theorem floor_word {a b c : ℕ} (ha : a ≤ 3000) (hb : b ≤ 3000) :
    floorWord a b c = stripe
      (fun n => (a-(600+20*n))^2+(600+20*n-b)^2+c) 81 := by
  exact (congrArg₂ (·+·) (congrArg₂ (·+·) (low_word ha) (high_word hb)) (stripe_same c 81).symm).trans
    ((congrArg (· + stripe (fun _ => c) 81) (stripe_plus _ _ 81).symm).trans (stripe_plus _ _ 81).symm)

theorem nodes_fit {a b c : ℕ} (hw : ValidNodes k) (ha : a ≤ 3000) (hb : b ≤ 3000)
    (hc : c ≤ 100000000) (h : admitsNodes k (floorWord a b c)) (hi : i < 81) :
    wordAt k i ≤ (a-(600+20*i))^2+(600+20*i-b)^2+c := by
  rw [floor_word ha hb] at h
  refine check_nodes (F:=fun n => (a-(600+20*n))^2+(600+20*n-b)^2+c) hw ?_ h hi
  intro n hn
  exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add
    (Nat.pow_le_pow_left (by omega : a-(600+20*n) ≤ 3000) _)
    (Nat.pow_le_pow_left (by omega : 600+20*n-b ≤ 3000) _)) hc) (by decide)

theorem terminal_fit {a : ℕ} (hw : ValidNodes k) (ha : a ≤ 319)
    (h : admitsNodes k (lowWord (5*a+1000))) (hi : i < 81) :
    wordAt k i ≤ (5*a+1000-(600+20*i))^2 := by
  rw [low_word (by omega)] at h
  refine check_nodes (F:=fun n => (5*a+1000-(600+20*n))^2) hw ?_ h hi
  intro n _
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : 5*a+1000-(600+20*n) ≤ 3000) _) (by decide)

end Wits.Gaussian.V14.Geo
