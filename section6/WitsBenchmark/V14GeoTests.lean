/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoCells
public import WitsBenchmark.PracJoin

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

def margin (p : Parameters) (T : ℝ → ℝ) (r v : ℝ) :=
    let h := p.fit T
    let ν := ProbabilityTheory.cond p.source (Ioi r)
    ((∫ x, row 0.04 (R h) x (T x) ∂ν) + Packet.L p.source (Iic r) T h) -
    (0.04*(∫ x, (v-x)^2 ∂ν)+∫ y, harm (Packet.P p.source (Iic r) T y) (φ v y)*
        (v-Packet.H p.source (Iic r) T y)^2)

theorem margin_nonpos (hc : ComparisonAt p T a r) (v : ℝ) : margin p T r v ≤ 0 :=
  sub_nonpos.mpr (hc.2.1 v)

def offset (A Q : ℝ) := 6.74+0.36*(Q-3)+0.025*(A-4)

theorem offset_le (ha : a ∈ Icc (4:ℝ) 11.4) (hq : q ∈ Icc (1.5:ℝ) 4.2) :
    offset a q ∈ Icc (6.19:ℝ) 7.4 ∧ 0 < offset a q-q := by
  unfold offset
  rcases ha with ⟨ha,hb⟩
  rcases hq with ⟨h1,h2⟩
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

def testSignal (a i j : ℝ) := a + offset ((i+1)/10) ((j+1)/40)

def aCell (a i : ℝ) := i ∈ Icc (40:ℝ) 113 ∧ 10*a ∈ Icc i (i+1)

theorem a_cover (ha : a ∈ Ioo (4:ℝ) 11.222) : ∃ i : ℤ, aCell a i := by
  obtain ⟨h1,h2,h3⟩ := lower_index (l:=40) (r:=114) (x:=10*a)
    (by norm_num;linarith [ha.1]) (by norm_num;linarith [ha.2])
  norm_num at h1
  exact ⟨⌊10*a⌋,h1,h2,h3.le⟩

theorem incident (hx : OutCut (R h) T a r) (hf : FutureAt h T a r)
    (hu : Outgoing (R h) a r u) : active (r-a) (u-r) (R h u) := by
  have h1 := (hf.2 u hu.2.1).1
  exact ⟨⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩,by linarith [hu.1],R_nn h _,h1⟩

def FarFloor (h T : ℝ → ℝ) (a r : ℝ) :=
    ∀ s : ℝ, 0 ≤ s → 0.036 * max (8.30-(r-a)-s) 0 ^ 2 ≤ row 0.04 (R h) (r+s) (T (r+s))

/-- The three numerical comparisons on lines 3339–3346, as distinct obligations. -/
structure Comparisons (p : Parameters) (T : ℝ → ℝ) (a r : ℝ) : Prop where
  cutoff : ∀ i : ℤ, aCell a i → r=a+4.2 →
    0.0220 ≤ margin p T r (testSignal a i 167)
  excludedCells : ∀ u, Outgoing (R (p.fit T)) a r u → ∀ i j α k : ℤ, aCell a i →
    covered (r-a) (u-r) (R (p.fit T) u) j α k → retained j α k → excluded j α k →
    0.0035 ≤ margin p T r (testSignal a i j)
  farCells : ∀ i j : ℤ, aCell a i → (j:ℝ) ∈ Icc (60:ℝ) 167 →
    40*(r-a) ∈ Icc (j:ℝ) (j+1) → FarFloor (p.fit T) T a r →
    0.0150 ≤ margin p T r (testSignal a i j)

theorem genuine (hc : ComparisonAt p T a r) (ha : a ∈ Ioo (4:ℝ) 11.222)
    (hx : OutCut (R (p.fit T)) T a r) (hn : Comparisons p T a r) : r < a+4.2 := by
  obtain ⟨i,hi⟩ := a_cover ha
  apply lt_of_le_of_ne hx.1.2
  intro he
  exact (by norm_num : ¬(0.0220:ℝ) ≤ 0) ((hn.cutoff i hi he).trans (margin_nonpos hc _))

theorem passed (hc : ComparisonAt p T a r) (ha : a ∈ Ioo (4:ℝ) 11.222)
    (hx : OutCut (R (p.fit T)) T a r) (hf : FutureAt (p.fit T) T a r)
    (hn : Comparisons p T a r) (hu : Outgoing (R (p.fit T)) a r u) :
    r-a ∈ Ioo (2.15:ℝ) 4.15 ∧ u-a ∈ Ioo (4.60:ℝ) 8.15 ∧
    0 < u-r ∧ R (p.fit T) u < 0.32 ∧ 4.20 < u-a-gamma (r-a) := by
  obtain ⟨i,hi⟩ := a_cover ha
  have ht := incident hx hf hu
  obtain ⟨j,α,k,hk⟩ := cover ht
  have hex : ¬ excluded j α k := by
    intro he
    have hm := hn.excludedCells u hu i j α k hi hk (retain ht hk) he
    exact (by norm_num : ¬(0.0035:ℝ) ≤ 0) (hm.trans (margin_nonpos hc _))
  have hp := safe_outcome hk hex
  rwa [show r-a+(u-r)=u-a by ring] at hp

theorem no_far_floor (hc : ComparisonAt p T a r) (ha : a ∈ Ioo (4:ℝ) 11.222)
    (hx : OutCut (R (p.fit T)) T a r) (hn : Comparisons p T a r) :
    ¬ FarFloor (p.fit T) T a r := by
  obtain ⟨i,hi⟩ := a_cover ha
  obtain ⟨j,hj,hj',_⟩ := q_index (show r-a ∈ Icc (1.5:ℝ) 4.2 from
    ⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩)
  intro he
  have hm := hn.farCells i j hi hj hj' he
  exact (by norm_num : ¬(0.0150:ℝ) ≤ 0) (hm.trans (margin_nonpos hc _))

end Wits.Gaussian.V14.Geo
