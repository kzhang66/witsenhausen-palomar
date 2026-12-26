/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterTiltPrefix

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


open Saving.Near
variable {D β L A Q M g : ℝ}

def baseOdds (M D z : ℝ) := M*exp (-D*(z+D/2))

theorem odds_identity (M D z : ℝ) :
    baseOdds M D z * φ 0 z = M*bell (z+D) := by
  rw [baseOdds,φ,bell,normalize,normalize,W,W,zero_sub,zero_sub,neg_sq,neg_sq,
    mul_mul_mul_comm M,←exp_add]
  ring_nf

theorem odds_estimate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (ha : A ≤ a) (hq : Q ≤ q) (hQ : 0 ≤ Q)
    (hm : M ≤ tail p (A-L)/tail p (A+Q)-1) (hM : 0 < M)
    (hD : u-a ≤ D) (hz : 1 ≤ u-a+z) :
    baseOdds M (D+β) z ≤ prob p.source (Iic (a+q)) T u z := by
  rw [prob,le_div_iff₀ (phi_pos _ _),odds_identity]
  have hh := prior_charge ht hp hk hi ho hl hw hz ha hq hQ hm
  rw [show a+(u-a+z) = u+z by ring] at hh
  apply le_trans _ hh
  exact mul_le_mul_of_nonneg_left
    (bell_order (by linarith only [hz,(band_data hw).2.1]) (by linarith only [hD])) hM.le

theorem trace_bound (ht : T ∈ p.canonical) (ho : Opt (p.k^2) (R (p.fit T)) r u)
    (hg : 0 < g) (hgap : g ≤ u-leftSignal T r)
    (hv : 0 < v) (hb : v ≤ prob p.source (Iic r) T u z) (hz : z < 0) :
    barrier (g*v/(1+v)) (-z) ≤ max (u-p.fit T (u+z)) 0 := by
  have hh := (switch_order (Saving.pair ht) ho hgap).1
  have hl := kept_upper (source_halves p r).1 ht.1.sig hh (u+z)
  have hp := hv.trans_le hb
  refine (barrier_mono (by linarith only [hz]) ?_).trans
    ((lemma_E14 (Saving.pair ht) ho hg hgap).1 z hz)
  rw [Trace.F,Trace.U,div_le_div_iff₀ (by positivity) (by positivity)]
  have hn := mul_le_mul_of_nonneg_left
    (show g ≤ u-H p.source (Iic r) T (u+z) by linarith only [hl]) hp.le
  linarith only [mul_le_mul_of_nonneg_left hb hg.le,
    mul_le_mul_of_nonneg_right hn (show 0 ≤ 1+v by positivity)]


end Wits.Gaussian.V14.Geo.OuterTrial
