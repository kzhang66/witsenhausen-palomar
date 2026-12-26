/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoExterior
public import WitsBenchmark.V14GeoEnclosures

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

def NearPair (f : ℝ → ℝ) (b a : ℝ) :=
  f b < 0.16 ∧ f a < 0.16 ∧ 6.193 < a-b ∧ a-b < 7.222

def FullSwitch (f : ℝ → ℝ) (a b : ℝ) :=
  ∃ r ∈ Icc a b, r-a ∈ Ioo (2.5:ℝ) 4 ∧ b-r ∈ Ioo (2.5:ℝ) 4 ∧
    ExactlyTwo f a b r ∧ (∀ y ∈ Icc a b, Tie f y ↔ y=r) ∧
    (∀ x ∈ Icc a r, BranchData f a x) ∧ StrictMonoOn (inverseBranch f a) (Icc a r) ∧
    (∀ x ∈ Icc r b, BranchData f b x) ∧ StrictMonoOn (inverseBranch f b) (Icc r b)

structure Locations (f : ℝ → ℝ) : Prop where
  first : ∃ b a, Next f b a ∧ b ≤ 4 ∧ 4 < a ∧ a < 11.222
  central : ∀ b a, Next f b a → b ≤ 4 → -4 ≤ a → NearPair f b a
  bounds : ∀ a b, Next f a b →
    (a ∈ Ioc (4:ℝ) 5.20 → 6.134 < b-a) ∧
    (a ∈ Ioc (5.20:ℝ) 6.52 → 5.80 < b-a) ∧
    (a ∈ Ioc (6.52:ℝ) 8 → 5.60 < b-a)

theorem inner (ht : T ∈ p.canonical) (hl : Locations (R (p.fit T)))
    (hn : Next (R (p.fit T)) b a) (hb : b ≤ 4) (ha : -4 ≤ a) :
    SingleSwitch (R (p.fit T)) b a ∧ FullSwitch (R (p.fit T)) b a := by
  obtain ⟨h1,h2,h3,h4⟩ := hl.central b a hn hb ha
  exact ⟨switch_of_gap_bounds ht hn.1 h1 hn.2.1 h2 h3.le h4.le,
    full_pair ht hn.1 h1 hn.2.1 h2 h3.le h4.le⟩

def Numerical (p : Parameters) (T : ℝ → ℝ) :=
  ∀ b a r, Next (R (p.fit T)) b a → b ≤ 4 → a ∈ Ioo (4:ℝ) 11.222 →
  NearPair (R (p.fit T)) b a → OutCut (R (p.fit T)) T a r → Comparisons p T a r

def Side (f T : ℝ → ℝ) :=
  (∀ b a, Next f b a → b ≤ 4 → -4 ≤ a →
    NearPair f b a ∧ SingleSwitch f b a ∧ FullSwitch f b a) ∧
  ∃ c a r b, Next f c a ∧ c ≤ 4 ∧ FullSwitch f c a ∧ Exterior f T a b r ∧
    b ∈ Ioo (10.134:ℝ) 19.70 ∧ StrictMonoOn (inverseBranch f b) (Icc r b)

theorem right_side (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hl : Locations (R (p.fit T))) (hn : Numerical p T) : Side (R (p.fit T)) T := by
  refine ⟨fun b a hx hb ha => ⟨hl.central _ _ hx hb ha,inner ht hl hx hb ha⟩,?_⟩
  obtain ⟨c,a,h1,h2,h3,h4⟩ := hl.first
  have h5 : -4 ≤ a := by linarith
  have hm := hl.central _ _ h1 h2 h5
  obtain ⟨r,b,he⟩ := exterior ht hk h1.2.1 hm.2.1 ⟨h3,h4⟩
    (fun r => hn c a r h1 h2 ⟨h3,h4⟩ hm)
  obtain ⟨hl1,hl2,hl3⟩ := hl.bounds _ _ he.incoming.next
  exact ⟨c,a,r,b,h1,h2,(inner ht hl h1 h2 h5).2,he,position he.start hl1 hl2 hl3 he.spacing,
    incoming_strict he.incoming⟩

theorem reflected (ht : T ∈ p.canonical) :
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
      ∀ x, R (p.fit U) x = R (p.fit T) (-x) := by
  have h := Remote.reflect_policy (Remote.canonical_policy ht)
  obtain ⟨r,hr,hu⟩ := p.exact_optimal_rep h.adm h.best
  refine ⟨p.T r,(p.in_canonical hr).1,hu.1.symm,fun x => ?_⟩
  have he : p.fit (p.T r) = Remote.flipLaw (p.fit T) := by
    rw [h.fit]
    exact congrArg post (Measure.map_congr hu.1).symm
  rw [he,Remote.reflect_risk ht.1.recv]

theorem both (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hl : ∀ U ∈ p.canonical, Locations (R (p.fit U)))
    (hn : ∀ U ∈ p.canonical, Numerical p U) :
    Side (R (p.fit T)) T ∧
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧ Side (fun x => R (p.fit T) (-x)) U := by
  obtain ⟨U,hu,h1,h2⟩ := reflected ht
  rw [← funext h2]
  exact ⟨right_side ht hk (hl T ht) (hn T ht),U,hu,h1,right_side hu hk (hl U hu) (hn U hu)⟩

end Wits.Gaussian.V14.Geo
