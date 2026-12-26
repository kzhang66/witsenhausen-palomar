/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTraceRoots
public import WitsBenchmark.PracTraceExit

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

def LocalBox (ρ L : ℝ) := (ρ=0.22 ∧ L=4.55) ∨ (ρ=0.20 ∧ L=4.95) ∨ (ρ=0.16 ∧ L=5.45)

structure LocalChecks (ρ L : ℝ) : Prop where
  bend : ∀ d ∈ Ico (0:ℝ) 0.90, ∃ ℓ t c, 0 ≤ ℓ ∧ 0 ≤ t ∧
    SquareTest (curveDen d ℓ t) (curveNum d ℓ t) c ∧ 0.0316 ≤ curvedFloor ρ L d ℓ t c
  middle : ∀ d ∈ Icc (0.15:ℝ) 2.55, ∃ μ ℓ θ c, offsetTest d μ ℓ θ c ∧
    (d < 0.90 → max (5*d) (min 3 (d/0.18)) < shiftedFloor ρ d μ ℓ c) ∧
    (0.90 ≤ d → L < shiftedFloor ρ d μ ℓ c)

def TightMoves (f : ℝ → ℝ) (a L : ℝ) :=
  ∀ x ∈ Icc 0 L, ∀ u, Opt 0.04 f (a+x) u → u-a < 0.90 →
    u-a ≤ 0.20*x ∧ (x ∈ Icc (1.2:ℝ) 3 → u-a ≤ 0.18*x)

theorem box_numbers (hb : LocalBox ρ L) : ρ ≤ 0.22 ∧ 1.21 ≤ L ∧ L ≤ 5.75 := by
  rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num

theorem local_rising (ht : T ∈ p.canonical) (hr : R (p.fit T) a ≤ ρ)
    (h : LocalChecks ρ L) : RisingTest (R (p.fit T)) a L := by
  intro x hx d hd hs
  obtain ⟨ℓ,t,c,hl,hu,h1,h2⟩ := h.bend d hd
  exact h2.trans (eq_S4_18 ht hr hl (.inr ⟨hu,hx.2,hs⟩) h1)

theorem local_split (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ ρ) (h : LocalChecks ρ L) : SplitRows (R (p.fit T)) a L := by
  intro x hx u ho
  by_contra! hn
  obtain ⟨μ,ℓ,θ,c,hs,_,h1⟩ := h.middle (u-a) ⟨by linarith only [hn.1],hn.2⟩
  exact (not_lt_of_ge hx.2) ((h1 hn.1).trans_le
    (eq_S4_17 ht ha hr (by linarith only [hn.1] : 0 < u-a) (by rwa [add_sub_cancel]) hs))

theorem local_move (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ ρ) (hb : LocalBox ρ L) (h : LocalChecks ρ L) :
    TightMoves (R (p.fit T)) a L := by
  intro x hx u ho hd
  obtain ⟨hr',_,hL⟩ := box_numbers hb
  have h0 := (near_coords ht ha (hr.trans hr') (x:=x) ⟨hx.1,hx.2.trans hL⟩ ho).1
  have ho' : Opt 0.04 (R (p.fit T)) (a+x) (a+(u-a)) := by rwa [add_sub_cancel]
  rcases le_total (u-a) 0.15 with h1|h1
  · refine ⟨?_,fun hs => by linarith only [hs.1,h1]⟩
    rcases le_total x 1.21 with hx'|hx'
    · exact start_displacement (actual ht) ha (hr.trans hr') ho' h0
        (by linarith only [h1,reach_bounds.1]) hx'
    linarith only [h1,hx']
  obtain ⟨μ,ℓ,θ,c,hs,h2,_⟩ := h.middle (u-a) ⟨h1,by linarith only [hd]⟩
  have h3 := max_lt_iff.mp ((h2 hd).trans_le (eq_S4_17 ht ha hr (by linarith) ho' hs))
  refine ⟨by linarith only [h3.1],fun h4 => ?_⟩
  have h5 := (min_lt_iff.mp h3.2).resolve_left (not_lt.mpr h4.2)
  rw [div_lt_iff₀ (by norm_num)] at h5
  linarith only [h5]

end Wits.Gaussian.Local.Low
