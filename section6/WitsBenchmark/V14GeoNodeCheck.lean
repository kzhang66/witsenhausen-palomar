/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoNodeWords_M
public import WitsBenchmark.V14GeoNodeProfile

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

def window (w k : ℕ) := (w >>> (128*k)) % blockBase^81

theorem sample_clip (w k n : ℕ) : wordAt (w >>> (128*k)) n = wordAt w (k+n) := by
  rw [wordAt,wordAt,← Nat.shiftRight_add,Nat.left_distrib]

theorem stripe_congr {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : stripe f n = stripe g n := by
  rw [stripe_sum,stripe_sum]
  exact Finset.sum_congr rfl (fun i hi => by rw [h i (Finset.mem_range.mp hi)])

theorem clip_stripe {F : ℕ → ℕ} (hf : ∀ n < m, F n < blockBase)
    (hk : k+n ≤ m) :
    (stripe F m >>> (128*k)) % blockBase^n = stripe (fun j => F (k+j)) n := by
  rw [← unpack_word]
  refine stripe_congr ?_
  intro j hj
  rw [sample_clip]
  exact stripe_read _ (fun _ hm => hf _ (Finset.mem_range.mp hm)) (by omega)

theorem window_stripe {F : ℕ → ℕ} (hf : ∀ n < 241, F n < blockBase)
    (hk : k ≤ 160) : window (stripe F 241) k = stripe (fun n => F (k+n)) 81 :=
  clip_stripe hf (by omega : k+81 ≤ 241)

end Wits.Gaussian.V14.Geo
