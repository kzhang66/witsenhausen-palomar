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

def RisingTest (f : ℝ → ℝ) (a L : ℝ) :=
  ∀ x ∈ Icc (0:ℝ) L, ∀ d ∈ Ico (0:ℝ) 0.90, RootAt f a x d →
    0.0316 ≤ deriv (deriv f) (a+d)/2

theorem only_rising (hf : Forced f) (hu : RisingTest f a L) (hx : x ∈ Icc (0:ℝ) L)
    (hd : d ∈ Ico (0:ℝ) 0.90) (he : e ∈ Ico (0:ℝ) 0.90)
    (hr : RootAt f a x d) (hr' : RootAt f a x e) (hh : d < e) : False := by
  let G := fun z => deriv f (a+z)-0.08*(x-z)
  have h1 (z : ℝ) : HasDerivAt G (deriv (deriv f) (a+z)+0.08) z := by
    refine HasDerivAt.congr_deriv (((hf.diff₂ (a+z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_add a)).sub
      (((hasDerivAt_id' z).const_sub x).const_mul 0.08)) ?_
    ring
  have hc : Continuous G := continuous_iff_continuousAt.mpr (fun z => (h1 z).continuousAt)
  apply no_two_rising hc (sub_eq_zero.mpr hr) (sub_eq_zero.mpr hr') _ hh
  intro z hz hh'
  rw [(h1 z).deriv]
  have h2 := hu x hx z ⟨hd.1.trans hz.1,hz.2.trans_lt he.2⟩ (sub_eq_zero.mp hh')
  linarith only [h2]

theorem stationary_unique (hf : Forced f) (hu : RisingTest f a L) (hx : x ∈ Icc (0:ℝ) L)
    (hd : d ∈ Ico (0:ℝ) 0.90) (he : e ∈ Ico (0:ℝ) 0.90)
    (hr : RootAt f a x d) (hr' : RootAt f a x e) : d=e := by
  exact le_antisymm (le_of_not_gt (only_rising hf hu hx he hd hr' hr))
    (le_of_not_gt (only_rising hf hu hx hd he hr hr'))

end Wits.Gaussian.Local.Low
