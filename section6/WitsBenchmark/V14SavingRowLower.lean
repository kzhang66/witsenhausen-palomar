/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingKnotCode
public import WitsBenchmark.V14SavingEntryJump

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

def harmonicCell (v d t : ℝ) (j : ℕ) :=
  ((step j)^2*shortSum (step (j+1)) t-v)/t-v+0.04*step j*(2*d+step j)

def savedLower (v d t : ℝ) (j : ℕ) :=
  max (harmonicCell v d t j)
    (if j < 194 then max 0 (firstGrid v d (step j) (step (j+1))) else 0)

theorem c_grid (ht : T ∈ p.canonical)
    (ho : Wits.Opt 0.04 (R (p.fit T)) r u)
    (hv : R (p.fit T) u ≤ v) (hd : 0 ≤ d) (hD : d ≤ u-r) (h : 0 < t)
    (j : ℕ) (he : e ∈ Icc (step j) (step (j+1))) :
    savedLower v d t j ≤ C (R (p.fit T)) r u e := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  obtain ⟨K,hK,hg⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ y, |p.fit T y| ≤ 2*|y|+K :=
    ⟨_,by have := p.hs;positivity,(Remote.canonical_policy ht).recv⟩
  have ha : 0 ≤ step j := by unfold step; positivity
  refine max_le ?_ ?_
  · have hm := binary_grid hc hK hg h ha he.1 he.2 hv
    have hl := mul_le_mul he.1 (show 2*d+step j ≤ 2*(u-r)+e from by linarith only [hD,he.1])
      (by linarith only [hd,ha]) (ha.trans he.1)
    unfold harmonicCell C
    linarith only [hl,hm,hv]
  split_ifs with hj
  · have hu : step (j+1) ≤ 1.94 := by
      have hm : (j:ℝ)+1 ≤ 194 := by exact_mod_cast hj
      unfold step
      push_cast
      linarith only [hm]
    exact lower_grid (actual ht) ho hv hd hD ha he.1 he.2 hu
  exact C_sign ho e

theorem integer_lower (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ho : Wits.Opt 0.04 (R (p.fit T)) r u)
    (hv : R (p.fit T) u ≤ v) (hd : 0 ≤ d) (hD : d ≤ u-r)
    (B : ℕ → ℤ) (hB : ∀ j < 800, ∃ t > 0, (B j:ℝ)/10^9 ≤ savedLower v d t j)
    {i : ℕ} (hi : i ≤ 320) :
    A (R (p.fit T)) T r u (knot i) ≤ max ((winningScore B i:ℝ)/10^9) (far v d (knot i)) := by
  have hx := (Remote.canonical_policy ht).opt
  rw [hk] at hx
  apply price_to_knot hi B hx ho (R_nn _) hD hv
  intro j hj e he
  obtain ⟨t,hp,hg⟩ := hB j hj
  exact hg.trans (c_grid ht ho hv hd hD hp j he)

end Wits.Gaussian.V14.Saving
