/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoTablePrice
public import WitsBenchmark.V14GeoFlight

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
variable {i j α k N : ℝ}

def cutValues (n : ℕ) := max (sqrt 0.036*4.2-0.2*((n:ℝ)*0.1)) 0 ^2
def farValues (j : ℝ) (n : ℕ) := 0.036*max (8.30-(j+1)/40-(n:ℝ)*0.1) 0 ^2
def press (p : Parameters) (i j α k N : ℝ) :=
  max 0 (M₀ p (i/10) (j/40) * ((max ((j+α)/40-gamma ((j+1)/40)) 0)^2 *
      (overlap ((j+α+2)/40+meanShift p (i/10) (j/40)) N-N*TableBound.Q ((j+α)/40-1))-
      N*((k+1)/100)))

theorem known_future (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a < 0.16)
    (hx : OutCut (R (p.fit T)) T a r) : FutureAt (p.fit T) T a r := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  have hm : Monotone (p.fit T) := post_mono _
  obtain ⟨B,hb,hg⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |p.fit T y| ≤ 2*|y|+B :=
    ⟨_,by have := p.hs;positivity,(Remote.canonical_policy ht).recv⟩
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  exact future_at hc hm hb hg ha hr ho hx

theorem cut_rows (hf : FutureAt (p.fit T) T a r) (he : r=a+4.2) (n : ℕ) :
    cutValues n ∈ Icc (0:ℝ) (costAt p T (sourceKnot r n)) := by
  have ht := hf.1 ((n:ℝ)*0.1) (by positivity)
  rw [show r-a=4.2 by linarith] at ht
  exact ⟨sq_nonneg _,ht⟩

theorem far_rows (hf : FarFloor (p.fit T) T a r) (hj : 40*(r-a) ∈ Icc j (j+1))
    (n : ℕ) : farValues j n ∈ Icc (0:ℝ) (costAt p T (sourceKnot r n)) := by
  refine ⟨mul_nonneg (by norm_num) (sq_nonneg _),?_⟩
  refine le_trans ?_ (hf ((n:ℝ)*0.1) (by positivity))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (by linarith only [hj.2]) le_rfl) _) (by norm_num)

theorem exit_rows (hf : FutureAt (p.fit T) T a r)
    (hu : Outgoing (R (p.fit T)) a r u)
    (hc : covered (r-a) (u-r) (R (p.fit T) u) j α k)
    {F : ℕ → ℝ} (hv : Flight α k F) (n : ℕ) (hn : n ≤ 80) :
    F n ∈ Icc (0:ℝ) (costAt p T (sourceKnot r n)) := by
  obtain ⟨e,he,hr,hm⟩ := (hf.2 u hu.2.1).2 ((n:ℝ)*0.1) (by positivity)
  rw [costAt,sourceKnot,hr,show (n:ℝ)*0.1=(n:ℝ)/10 by ring]
  exact flight_bound hv hc.2.2.2.2.1 hc.2.2.2.2.2.1 he hm hn

theorem exit_gain (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hx : OutCut (R (p.fit T)) T a r) (hw : Windows T a (r-a))
    (ho : Outgoing (R (p.fit T)) a r u) (hi : aCell a i)
    (hc : covered (r-a) (u-r) (R (p.fit T) u) j α k) (hn : 0 < N) :
    press p i j α k N ≤ Packet.L p.source (Iic r) T (p.fit T) := by
  obtain ⟨⟨h1,h2⟩,_,_,⟨h3,h4⟩,⟨h5,h6⟩,⟨_,h7⟩,_⟩ := hc
  refine max_le (cap_nonneg ht r) (pressure_bound ht hp hx (comparison_at ht hk hx)
    hw ho ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn) <;> linarith [hi.2.1]

end Wits.Gaussian.V14.Geo
