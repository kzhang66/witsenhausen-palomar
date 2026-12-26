/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingFrontIncome
public import WitsBenchmark.V14SavingFrontMean_M
public import WitsBenchmark.V14SavingFrontTable

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}

variable {M N D : ℝ}

theorem pressure_bound (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hx : 4.60 < u-a) (hc : ∀ x < r, T x ≤ a+0.175)
    (hw : Saving.Front.Window T a (r-a))
    (ha : A ≤ a) (hq : Q ≤ r-a) (hQ : 0 ≤ Q)
    (hu : r-a ≤ 4.2) (hd : d ≤ u-a) (hD : u-a ≤ D)
    (hm : R (p.fit T) u ≤ M) (hn : 0 < N) :
    M₀ p A Q * ((max (d-0.175) 0)^2 *
      (overlap (D+meanShift p A Q) N-N*TableBound.Q (d-1))-N*M)
      ≤ Packet.L p.source (Iic r) T (p.fit T) := by
  have h1 := lower_envelope ht.1.sig hp ha hq hQ hu hw
  rw [add_sub_cancel] at h1
  exact pressure ht hk hc hx (M₀_pos p A hQ) hn h1 (shift_nn p A hQ) hd hD hm

def press (p : Parameters) (i j α k N : ℝ) :=
  max 0 (M₀ p (i/10) (j/40) * ((max ((j+α)/40-0.175) 0)^2 *
      (overlap ((j+α+2)/40+meanShift p (i/10) (j/40)) N-N*TableBound.Q ((j+α)/40-1))-
      N*((k+1)/100)))

variable {i j α k : ℝ}

theorem first_price (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (he : Exterior (R (p.fit T)) T a b r) (hc : ∀ x < r, T x ≤ a+0.175)
    (hw : Saving.Front.Window T a (r-a))
    (hm : Saving.EntryGrid a (r-a) (T r-r) (R (p.fit T) (T r)) i j α k) (hn : 0 < N) :
    press p (i+40) j α k N ≤ Packet.L p.source (Iic r) T (p.fit T) := by
  refine max_le (cap_nonneg ht r) (pressure_bound ht hp hk he.displacement.1 hc hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn)
  all_goals linarith only [he.distance.2,hm.a_mem.1,hm.q_mem.1,hm.q_mem.2,hm.q_index.1,
    hm.D_mem.1,hm.D_mem.2,hm.V_mem.2]


end Wits.Gaussian.V14.Geo.Opening
