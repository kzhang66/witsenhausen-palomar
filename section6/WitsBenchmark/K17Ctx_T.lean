/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.K17Row_M

@[expose] public section

/-! Reduced E.17: the test of one source interval with the fast scans, and the whole group. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Red
open Col (seqN seqZ seqN_eq seqZ_eq zm za zd zle zm_eq za_eq BT)
open Risk (RT)
set_option autoImplicit false
def outN' (a b : IS) : Bool := outIS a b
def ctxN (B : Box) (t : Tree) (Z : IB) (x : Env) : Bool :=
  cond (numTest B.t B.d x) (cond (sideTest B.t B.r B.o x)
  (cond (backN t (x.k.c.lo-Z.left.hi) (x.k.c.hi-Z.left.lo) x.F₁) (cond (frontN t (x.k.c.lo+Z.right.lo) (x.k.c.hi+Z.right.hi) x.F₂)
  (cond ((Z.left.clip (Z.dl.plus x.F₁.dr)).sub ⟨x.k.L₀,x.k.U₀⟩) (cond ((Z.right.clip (Z.dr.plus x.F₂.dl)).sub ⟨x.k.R₀,x.k.S₀⟩)
  (cond (backN t (x.k.c.lo-x.k.U₀) (x.k.c.hi-x.k.L₀) x.V₁) (cond (frontN t x.at₂.lo x.at₂.hi x.V₂)
  (cond (cond (decide (44040192000 < x.k.c.hi)) true (frontN t x.at₃.lo x.at₃.hi x.V₃)) (cond (x.V₁.dr.sub x.k.l) (cond (x.V₂.dl.sub x.k.r)
  (cond (decide (x.V₁.left.hi ≤ x.k.K ∧ x.k.gl ≤ x.V₁.gap.lo ∧ (x.k.gr ≤ 0 ∧ 0 ≤ x.V₂.gap.lo ∨ x.k.c.hi ≤ 44040192000 ∧ x.k.gr ≤ x.V₂.gap.lo) ∧
    0 < B.t.qhi (kup x.k.c.hi) ∧ 0 ≤ B.d.flo (kup x.k.c.hi) ∧ 0 < B.t.qlo (kdn x.k.c.lo) ∧
    x.k.tau.lo ≤ tauDn B.t B.d x.k.c.hi ∧ tauUp B.t B.d x.k.c.lo ≤ x.k.tau.hi)) (pieceTest B.t x)
  false) false) false) false) false) false) false) false) false) false) false) false
theorem ctxN_ok {B : Box} {t : Tree} {Z : IB} {x : Env} (h : ctxN B t Z x = true) : ctxTest B (bookOf t) Z x = true := by
  unfold ctxN at h
  simp only [cond_iff] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,g₁,g₂,g₃,g₄⟩ := h
  have h₉' : (decide (44040192000 < x.k.c.hi) || frontTest (bookOf t) x.at₃.lo x.at₃.hi x.V₃) = true := by
    cases hd : decide (44040192000 < x.k.c.hi) with
    | true => rfl
    | false => rw [hd] at h₉;exact frontN_ok h₉
  unfold ctxTest hullTest nearTest
  (try dsimp only)
  rw [h₁,h₂,backN_ok h₃,frontN_ok h₄,h₅,h₆,backN_ok h₇,frontN_ok h₈,h₉',g₁,g₂,g₃,g₄]
  rfl
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Red

