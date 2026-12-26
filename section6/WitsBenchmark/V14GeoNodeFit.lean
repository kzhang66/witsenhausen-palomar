/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoNodeCheck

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

def lowWord (a : ℕ) :=
  let k := 3000-a
  window (descWord (k%20)) (k/20)

def highWord (a : ℕ) :=
  let k := 3000-a
  window (ascWord (k%20)) (k/20)

theorem low_word (hi : i ≤ 3000) :
    lowWord i = stripe (fun n => (i-(600+20*n))^2) 81 := by
  have hpt (n : ℕ) (_ : n < 81) :
      descPoint ((3000-i)%20) ((3000-i)/20+n) = (i-(600+20*n))^2 := by
    unfold descPoint
    exact congrArg (fun x : ℕ => x^2) (by omega : 2400-((3000-i)%20+20*((3000-i)/20+n)) = i-(600+20*n))
  have he : ∀ n < 241, descPoint ((3000-i)%20) n < blockBase := by
    intro n _
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.sub_le _ _) _) (by decide)
  have hclip := window_stripe he (by omega : (3000-i)/20 ≤ 160)
  have heq := congrArg (fun t => window t ((3000-i)/20))
    (descWord_eq ((3000-i)%20) (by omega))
  exact Eq.trans (heq.trans hclip) (stripe_congr hpt)

theorem high_word (hi : i ≤ 3000) :
    highWord i = stripe (fun n => (600+20*n-i)^2) 81 := by
  have hpt (n : ℕ) (_ : n < 81) :
      ascPoint ((3000-i)%20) ((3000-i)/20+n) = (600+20*n-i)^2 := by
    unfold ascPoint
    exact congrArg (fun x : ℕ => x^2) (by omega : (3000-i)%20+20*((3000-i)/20+n)-2400 = 600+20*n-i)
  have he : ∀ n < 241, ascPoint ((3000-i)%20) n < blockBase := by
    intro n hn
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega :
      (3000-i)%20+20*n-2400 ≤ 2420) 2) (by decide)
  have hclip := window_stripe he (by omega : (3000-i)/20 ≤ 160)
  have heq := congrArg (fun t => window t ((3000-i)/20))
    (ascWord_eq ((3000-i)%20) (by omega))
  exact Eq.trans (heq.trans hclip) (stripe_congr hpt)

end Wits.Gaussian.V14.Geo
