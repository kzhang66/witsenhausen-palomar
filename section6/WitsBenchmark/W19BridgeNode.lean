/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.W19BridgeShift
public import WitsBenchmark.W19Node

@[expose] public section

/-! Two links to the evaluator: the positions of nodes and ends as `posR` of `W19Node`, and the
mesh sums as the polynomial sums `sC`, `sP`, `sR` of `W19Seg`. -/
namespace W19.Bridge
open Finset
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian.V13.Flow (left right cut)
open Wits.Gaussian.V13.FixedPath (ruleNode)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix (Site ix location mapped span)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Score (point)
open Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic (mesh)
variable {m : ℕ}

theorem mapped_pos (c : PCell) (a u : ℝ) :
    mapped (left c a) (right c a) u = posR c.l c.r (mixR (a*c.vl) (a*c.vr) u) u := by
  rw [posR_eq]
  rfl
/-- Quadrature node `k` of a cell at time `a`. -/
theorem point_pos (c : PCell) (a : ℝ) (k : Fin 48) :
    point c a k = posR c.l c.r (mixR (a*c.vl) (a*c.vr) (ruleNode k)) (ruleNode k) := mapped_pos c a _
theorem location_pos (C : Fin (m+1) → PCell) (t : ℝ) (s : Site m) :
    location C t s = posR (C (ix s).1).l (C (ix s).1).r
      (mixR (t*(C (ix s).1).vl) (t*(C (ix s).1).vr) (ruleNode (ix s).2)) (ruleNode (ix s).2) :=
  mapped_pos _ _ _
theorem left_pos (c : PCell) (a : ℝ) : left c a = posR c.l c.r (mixR (a*c.vl) (a*c.vr) (-1)) (-1) := by
  rw [posR_eq]
  unfold left cut
  ring
theorem right_pos (c : PCell) (a : ℝ) : right c a = posR c.l c.r (mixR (a*c.vl) (a*c.vr) 1) 1 := by
  rw [posR_eq]
  unfold right cut
  ring
/-- The end seen from side `e` of cut `f` is the end `-1` or `1` of its cell. -/
theorem endPt_pos (C : Fin (m+1) → PCell) (a : ℝ) (f : Fin m) (e : Bool) :
    endPt C a f e = posR (C (endCell f e)).l (C (endCell f e)).r
      (mixR (a*(C (endCell f e)).vl) (a*(C (endCell f e)).vr) (bif e then -1 else 1)) (bif e then -1 else 1) := by
  cases e
  · exact right_pos _ _
  · exact left_pos _ _

variable (P : Panel) (D : Data) (Y J : ℤ → ℝ) (H : ℕ)

theorem priceSum_eq (c k : ℕ) (e : Bool) : priceSum D Y J H (cutAt P c) c k e =
    ∑ j ∈ mesh H, priceV D (Y j) k e*sP P D Y J j c (endAt k e) := rfl

/-- The mesh sum of a site is a polynomial in `4 β` up to the series remainders. -/
theorem siteSum_split (c i : ℕ) (β : ℝ) :
    |siteSum D Y J H (cutAt P c) c i β-
      ∑ q ∈ range (P.MT+1), (∑ j ∈ mesh H, sC D Y j i q*sP P D Y J j c i)*(4*β)^q| ≤
        ∑ j ∈ mesh H, sR P D Y j i β*|sP P D Y J j c i| := by
  have h : ∑ q ∈ range (P.MT+1), (∑ j ∈ mesh H, sC D Y j i q*sP P D Y J j c i)*(4*β)^q =
      ∑ j ∈ mesh H, (∑ q ∈ range (P.MT+1), sC D Y j i q*(4*β)^q)*sP P D Y J j c i := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun q _ => ?_
    ring
  rw [h]
  unfold siteSum
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  unfold sR
  rw [←abs_mul,sub_mul]
  exact le_rfl

end W19.Bridge
