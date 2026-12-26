/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTraceShift_M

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

def TravelSpec (ρ k p₁ j : ℝ) :=
  (ρ=0.24 ∧ k=4.8 ∧ p₁=4.35 ∧ j=3.34) ∨
  (ρ=0.27 ∧ k=3.55 ∧ p₁=3.32 ∧ j=2.96)

def TravelChecks (ρ k p₁ j : ℝ) :=
  (∀ d ∈ Icc (0.06:ℝ) 1.47, ∃ ℓ θ c, 0 ≤ ℓ ∧ θ ≤ 1 ∧
    SquareTest (shiftDen d 1 0 ℓ θ) (shiftNum d 1 0 θ) c ∧
      ∀ e ∈ Icc (0:ℝ) 3.1, min ((k+0.28*e)*d) (p₁+0.65*e) ≤ firstTravel d θ (1.5+e) ℓ ρ c) ∧
  (∀ d ∈ Icc (1.47:ℝ) 5.4, ∃ ℓ θ c, 0 ≤ ℓ ∧ θ ≤ d ∧
    SquareTest (effortDen d ℓ θ) (effortNum d ℓ θ) c ∧
      ∀ e ∈ Icc (0:ℝ) 3.1, (d ≤ 3.4 → p₁+0.65*e ≤ secondTravel d θ (1.5+e) ℓ ρ c) ∧
      (3.4 ≤ d → j+0.8*e ≤ secondTravel d θ (1.5+e) ℓ ρ c))

theorem travel_table (ht : T ∈ p.canonical) (hrow : TravelSpec ρ k p₁ j)
    (hchecks : TravelChecks ρ k p₁ j)
    (ho : Opt 0.04 (R (p.fit T)) r u) (hp : Opt 0.04 (R (p.fit T)) (r+s) (u+d))
    (hr : R (p.fit T) u ≤ ρ) (hd : 1.5 ≤ u-r) :
    let e := min (u-r) 4.6-1.5
    (d ∈ Icc (0.06:ℝ) 1.47 → min ((k+0.28*e)*d) (p₁+0.65*e) ≤ s) ∧
    (d ∈ Icc (1.47:ℝ) 3.4 → p₁+0.65*e ≤ s) ∧
    (3.4 ≤ d → j+0.8*e ≤ s) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  let e := min (u-r) 4.6-1.5
  have he : e ∈ Icc (0:ℝ) 3.1 :=
    ⟨sub_nonneg.mpr (le_min hd (by norm_num)),by unfold e;linarith only [min_le_right (u-r) (4.6:ℝ)]⟩
  have hD : 1.5+e ≤ u-r := by unfold e;linarith only [min_le_left (u-r) (4.6:ℝ)]
  have hh (h : d ∈ Icc (1.47:ℝ) 5.4) : (d ≤ 3.4 → p₁+0.65*e ≤ s) ∧ (3.4 ≤ d → j+0.8*e ≤ s) := by
    obtain ⟨ℓ,θ,c,hl,hu,hw,htest⟩ := hchecks.2 d h
    have h0 : 0 < d := lt_of_lt_of_le (by norm_num) h.1
    have hs := second_travel (post_cont _) (post_mono _) (by have := p.hs;positivity)
      (Remote.canonical_policy ht).recv ho hp hr h0 hl hu hD hw
    exact ⟨fun hm => ((htest e he).1 hm).trans hs,fun hm => ((htest e he).2 hm).trans hs⟩
  refine ⟨fun h => ?_,fun h => (hh ⟨h.1,h.2.trans (by norm_num)⟩).1 h.2,fun h => ?_⟩
  · obtain ⟨ℓ,θ,c,hl,hu,hw,htest⟩ := hchecks.1 d h
    exact (htest e he).trans (first_travel (post_cont _) (post_mono _) (by have := p.hs;positivity)
      (Remote.canonical_policy ht).recv ho hp hr hl hu hD hw)
  rcases le_total d 5.4 with hx|hx
  · exact (hh ⟨le_trans (by norm_num) h,hx⟩).2 h
  have hmax : ρ ≤ 0.27 ∧ j ≤ 3.34 := by
    rcases hrow with ⟨rfl,_,_,rfl⟩|⟨rfl,_,_,rfl⟩ <;> norm_num
  exact le_trans (add_le_add_left hmax.2 _) (far_travel hp (hr.trans hmax.1) hx hD he.1)

end Wits.Gaussian.Local.Low
