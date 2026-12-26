module

public import WitsBenchmark.A61Final
public import WitsBenchmark.ClmSharp_S

@[expose] public section

/-! Theorem 6.1 in the notation of the library. The first theorem localizes the branches of every optimal signal,
and the statements of `BenchmarkChallenge.lean` follow from it in `WitsBenchmark/Statements.lean`. -/

open MeasureTheory ProbabilityTheory Set Filter Topology

noncomputable section

namespace Wits.Gaussian.V14.Final

open Wits.Gaussian.V14.Inward Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference

set_option maxHeartbeats 9000000
set_option maxRecDepth 30000
set_option autoImplicit false

variable {S h : ℝ → ℝ}

/-- The geometry of every optimal signal. -/
theorem prior : PriorGeometryAndRows := Split.prior_open trivial trivial trivial

/-- Theorem 6.1 for every optimal pair. -/
theorem theorem61 (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    (∃ U ∈ classical.canonical, S =ᵐ[classical.source] U ∧ (∃ d, ClosedSix U d) ∧
      ∀ s, Set.ncard {x : ℝ | mirror s x ∈ Gain.jumps U ∧ x ∈ Ioc (0:ℝ) 49.4} = 6) ∧
    0 < benchmark - classical.optimum ∧ benchmark - classical.optimum < 9.82e-26 ∧
    rms classical.source (fun x => (I94 x-x)-(S x-x)) < 1.3e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (S w.1+w.2)) < 1.7e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (I94 w.1+w.2)) < 1.34e-7 ∧
    Admissible classical.source I94 h ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) - h (S w.1+w.2)) < 1.32e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) - h (I94 w.1+w.2)) < 1.34e-7 ∧
    classical.act I94 (classical.fit I94) S h < 1.32e-4 ∧
    0.166922310095540647682618169 < classical.optimum ∧
    classical.optimum < 0.166922310095540647682618269 ∧
    ⌊classical.optimum*10^24+1/2⌋ = 166922310095540647682618 ∧
    |classical.optimum-0.166922310095540647682618| < 5e-25 :=
  Claims.sharp_of_prior prior S h hs hp

/-- The 24-digit value of the optimal cost, without reference to a pair. -/
theorem optimum_digits : 0.166922310095540647682618169 < classical.optimum ∧
    classical.optimum < 0.166922310095540647682618269 ∧
    ⌊classical.optimum*10^24+1/2⌋ = 166922310095540647682618 := by
  obtain ⟨r,_,hs,hp⟩ := classical.optimum_attained
  have b := Claims.sharp_of_prior prior _ _ hs hp
  exact ⟨b.2.2.2.2.2.2.2.2.2.2.1,b.2.2.2.2.2.2.2.2.2.2.2.1,b.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end Wits.Gaussian.V14.Final

end
