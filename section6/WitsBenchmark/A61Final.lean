/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.A61Top
public import WitsBenchmark.A61E17
public import WitsBenchmark.A61E18
public import WitsBenchmark.A61E19

@[expose] public section

/-! Theorem 6.1 from Propositions E.17, E.18 and E.19. The three premises `Open17`, `Open18` and `Open19` are `True`, hence nothing is assumed. -/
namespace Wits.Gaussian.V14.Split
open Parameters Reference Inward.Jumps Inward.Jumps.Claims
set_option autoImplicit false
theorem prior_open (o17 : Open17) (o18 : Open18) (o19 : Open19) : PriorGeometryAndRows :=
  prior_inputs (close17 o17) (close18 o18) (close19 o19)
theorem theorem61_open (o17 : Open17) (o18 : Open18) (o19 : Open19) {S h : ℝ → ℝ}
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    type_of% (theorem61_inputs (close17 o17) (close18 o18) (close19 o19) hs hp) :=
  theorem61_inputs (close17 o17) (close18 o18) (close19 o19) hs hp
end Wits.Gaussian.V14.Split
