/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTraceChart

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

def NearConclusion (f : ℝ → ℝ) (a L : ℝ) :=
  SplitRows f a L ∧ TightMoves f a L ∧
  (∀ x ∈ Icc (0:ℝ) L, ∀ d ∈ Ico (0:ℝ) 0.90, ∀ e ∈ Ico (0:ℝ) 0.90,
    RootAt f a x d → RootAt f a x e → d=e) ∧
  (∀ x ∈ Icc (0:ℝ) L, ∀ u, Opt 0.04 f (a+x) u → u-a < 0.90 → NearChart f a L x u) ∧
  ((∀ x ∈ Icc (0:ℝ) L, ∀ u, Opt 0.04 f (a+x) u → u-a < 0.90) ∨ ∃! q, FirstDeparture f a L q)

theorem near_full (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ 0.22) (hl : 1.21 ≤ L) (hh : L ≤ 5.75)
    (hs : SplitRows (R (p.fit T)) a L) (hm : TightMoves (R (p.fit T)) a L)
    (hu : RisingTest (R (p.fit T)) a L) : NearConclusion (R (p.fit T)) a L := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hf := actual ht
  have hcoord (y : ℝ) (hy : y ∈ Icc 0 L) (w : ℝ) (hw : Opt 0.04 (R (p.fit T)) (a+y) w) :=
    (near_coords ht ha hr (x:=y) ⟨hy.1,hy.2.trans hh⟩ hw).1
  refine ⟨hs,hm,fun _ hx _ hd _ he => stationary_unique hf hu hx hd he,?_,
    first_exit ht ha hr hl hh hs⟩
  intro x hx u ho hd
  rcases hx.1.eq_or_lt with h|h
  · subst x
    have h1 := start_analytic ht ha hr (x:=0) ⟨le_rfl,by norm_num⟩
    refine ⟨inverseBranch (R (p.fit T)) a,h1.2.2.1,h1.1.1.unique h1.2.1 ho,
      h1.2.2.2.1,h1.2.2.2.2.1.trans (by norm_num),?_⟩
    have h2 : ∀ᶠ y in 𝓝 (a+0), y-a < 1.21 :=
      (show ContinuousAt (fun y : ℝ => y-a) (a+0) by fun_prop).eventually
        (gt_mem_nhds (by norm_num))
    filter_upwards [h2] with y hy
    intro hxy v hv _
    have ht' := start_analytic ht ha hr (x:=y-a) ⟨hxy.1,hy.le⟩
    rw [add_sub_cancel] at ht'
    exact ht'.1.1.unique ht'.2.1 hv
  exact near_chart_pos hf (risk_analytic (post_cont _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv) ha hu ⟨h,hx.2⟩ ⟨hcoord _ hx u ho,hd⟩ ho hcoord

theorem lemma_S4_6_boxes (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ ρ) (hb : LocalBox ρ L) (h : LocalChecks ρ L) :
    NearConclusion (R (p.fit T)) a L :=
  near_full ht ha (hr.trans (box_numbers hb).1) (box_numbers hb).2.1 (box_numbers hb).2.2
    (local_split ht ha hr h) (local_move ht ha hr hb h) (local_rising ht hr h)

end Wits.Gaussian.Local.Low
