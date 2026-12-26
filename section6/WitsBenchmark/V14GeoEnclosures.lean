/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoIncome
public import WitsBenchmark.V14GeoEnvelope

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q M N D : ℝ}

theorem pressure_bound (ht : T ∈ p.canonical) (hp : p.σ=5)
    (hx : OutCut (R (p.fit T)) T a r) (hc : ComparisonAt p T a r)
    (hw : Windows T a (r-a)) (ho : Outgoing (R (p.fit T)) a r u)
    (ha : A ≤ a) (hq : Q ≤ r-a) (hQ : 0 ≤ Q)
    (hu : r-a ≤ q) (hqq : q ≤ 4.2) (hd : d ≤ u-a) (hD : u-a ≤ D)
    (hm : R (p.fit T) u ≤ M) (hn : 0 < N) :
    M₀ p A Q * ((max (d-gamma q) 0)^2 *
      (overlap (D+meanShift p A Q) N-N*TableBound.Q (d-1))-N*M)
      ≤ Packet.L p.source (Iic r) T (p.fit T) := by
  have h1 := lower_envelope ht.1.sig hp ha hq hQ (hu.trans hqq) hw
  rw [add_sub_cancel] at h1
  have h2 := hQ.trans hq
  have h3 := gamma_order.monotoneOn ⟨h2,hu.trans hqq⟩ ⟨h2.trans hu,hqq⟩ hu
  exact pressure ht hc hx ho (M₀_pos p A hQ) hn h1 (shift_nn p A hQ) hd hD h3 hm

theorem envelopes (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hp : p.σ=5)
    (hb : Center (R (p.fit T)) b) (hm : R (p.fit T) b < 0.16)
    (ha : Center (R (p.fit T)) a) (hn : R (p.fit T) a < 0.16)
    (hl : 6.193 ≤ a-b) (hu : a-b ≤ 7.222)
    (hx : OutCut (R (p.fit T)) T a r) :
    (∀ A Q q d D M N u : ℝ, A ≤ a → Q ≤ r-a → 0 ≤ Q → r-a ≤ q → q ≤ 4.2 →
      d ≤ u-a → u-a ≤ D → R (p.fit T) u ≤ M → 0 < N → Outgoing (R (p.fit T)) a r u →
      M₀ p A Q * ((max (d-gamma q) 0)^2 *
        (overlap (D+meanShift p A Q) N-N*TableBound.Q (d-1))-N*M)
        ≤ Packet.L p.source (Iic r) T (p.fit T)) ∧
    ∀ A Q y z : ℝ, a ≤ A → r-a ≤ Q → Q ≤ 4.2 → y ≤ z → 1.5 ≤ y →
      Packet.P p.source (Iic r) T (a+z) ≤ envelope p A Q y := by
  have hw := windows ht hk hb hm ha hn hl hu hx
  constructor
  · intro A Q q d D M N u h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact pressure_bound ht hp hx (comparison_at ht hk hx) hw h10 h1 h2 h3 h4 h5 h6 h7 h8 h9
  intro A Q y z h1 h2 h3 h4 h5
  have hh := prefix_bound ht.1.sig hp h1 h2 ⟨by linarith [hx.1.1],h3⟩ hw h4 h5
  rwa [add_sub_cancel] at hh

end Wits.Gaussian.V14.Geo
