/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracChainQuotes

@[expose] public section

/-! ### PracChainBlocks_T -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

def spaceL : State → ℤ
  | .coarse _ => 0
  | .fine i _ => i.val+38
def spaceR : State → ℤ
  | .coarse _ => 0
  | .fine _ j => j.val+38

def lo (v : Vertex) := coord v-spaceL v.kind
def hi (v : Vertex) := coord v+spaceR v.kind
def occupied (v : Vertex) := Finset.Icc (lo v) (hi v)
def betweenSet (u v : Vertex) := Finset.Ioo (hi u) (lo v)
def rowPrice (i : ℤ) : State → ℕ
  | .coarse r => Route.pay (pointMass i) (1000000*(16+r.val))
  | .fine l r => vertexTotal (Finset.Icc (i-(l.val+38)) (i+(r.val+38))) i

def vertexPay (v : Vertex) := rowPrice (coord v) v.kind

theorem surrounding (v : Vertex) :
    coord v-88 ≤ lo v ∧ lo v ≤ coord v ∧ coord v ≤ hi v ∧ hi v ≤ coord v+88 := by
  unfold lo hi
  cases v.kind <;> simp only [spaceL,spaceR] <;> omega

theorem separated_blocks (he : legal u v) : hi u < lo v := by
  by_cases hl : coord v-coord u < 200
  · have hx := (he.2 hl).2
    have hd := he.1
    unfold hi lo
    generalize u.kind = k at *
    generalize v.kind = l at *
    cases k <;> cases l <;> simp only [noCollision,spaceL,spaceR,FitsShort] at hx ⊢ <;> omega
  have := surrounding u
  have := surrounding v
  omega

theorem along_block {i : ℤ} (hu : coord u=index a t) (hv : coord v=index z t)
    (ht : t ∈ Ico (0:ℝ) 1) (hi : i ∈ betweenSet u v) :
    a < site i ∧ site i < z := by
  obtain ⟨hl,hr⟩ := Finset.mem_Ioo.mp hi
  have ht1 := index_dist a ht
  have ht2 := index_dist z ht
  rw [← hu] at ht1
  rw [← hv] at ht2
  have hu' : (coord u:ℝ)+1 ≤ i := by
    exact_mod_cast (show coord u+1 ≤ i by have := surrounding u;omega)
  have hv' : (i:ℝ)+1 ≤ coord v := by
    exact_mod_cast (show i+1 ≤ coord v by have := surrounding v;omega)
  unfold site at *
  constructor <;> linarith [(abs_lt.mp ht1).1,(abs_lt.mp ht2).2]

end Wits.Gaussian.Local.Chain
end
end

/-! ### PracChainIntervals -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

theorem in_middle (hp : Consecutive S a z) (h1 : a < x) (h2 : x < z) :
    offer S h x = jointBid h a z x := by
  obtain ⟨hh,hl,hu⟩ := in_gap hp h1 h2
  rw [offer,if_neg hh,hl,hu]

theorem left_of_all (ha : a ∈ S) (hl : predC S a=none) (hx : x < a) :
    offer S h x = outsideBid h a x := by
  have hp := starts_here.mp hl
  have he : x ∉ S := fun hy => (not_le.mpr hx) (hp x hy)
  have h1 : predC S x=none := starts_here.mpr fun y hy => hx.le.trans (hp y hy)
  have h2 : succC S x=some a := after_iff.mpr ⟨ha,hx,fun y hy _ => hp y hy⟩
  rw [offer,if_neg he,h1,h2]

theorem right_of_all (ha : a ∈ S) (hr : succC S a=none) (hx : a < x) :
    offer S h x = outsideBid h a x := by
  have hp := ends_here.mp hr
  have he : x ∉ S := fun hy => (not_le.mpr hx) (hp x hy)
  have h1 : succC S x=none := ends_here.mpr fun y hy => (hp y hy).trans hx.le
  have h2 : predC S x=some a := before_iff.mpr ⟨ha,hx,fun y hy _ => hp y hy⟩
  rw [offer,if_neg he,h1,h2]

theorem matched (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (hS : CompleteCenters S (R h)) (ha : a ∈ S)
    (hx : |x-a| < 3.55) (hw : territory h a (predC S a) (succC S a) x) :
    offer S h x = selected h a x := by
  have ha' := ((hS _).mp ha).1
  have hd (z : ℝ) (hz : z ∈ S) (hne : z ≠ a) : 3.55 < |z-a| :=
    (separation hc hm hb hh ha' ((hS _).mp hz).1 hne).1
  rcases lt_trichotomy x a with hl|hl|hl
  · rw [territory,face,if_pos hl] at hw
    cases he : predC S a with
    | none =>
      simp only [he,owns] at hw
      rw [left_of_all ha he hl,outsideBid,if_pos hw]
    | some z =>
      simp only [he,owns] at hw
      have hp := prev_link ha he
      have hh' := hd _ hp.1 hp.2.2.1.ne
      rw [abs_of_neg (sub_neg.mpr hp.2.2.1)] at hh'
      rw [abs_of_neg (sub_neg.mpr hl)] at hx
      have ht : takes h a z x := hw
      rw [in_middle hp (by linarith) hl,jointBid,if_neg (unique_taker ht),if_pos ht]
  · subst x;rw [offer,if_pos ha]
  rw [territory,face,if_neg (not_lt.mpr hl.le)] at hw
  cases he : succC S a with
  | none =>
    simp only [he,owns] at hw
    rw [right_of_all ha he hl,outsideBid,if_pos hw]
  | some z =>
    simp only [he,owns] at hw
    have hp := next_link ha he
    have hh' := hd _ hp.2.1 hp.2.2.1.ne'
    rw [abs_of_pos (sub_pos.mpr hp.2.2.1)] at hh'
    rw [abs_of_pos (sub_pos.mpr hl)] at hx
    rw [in_middle hp hl (by linarith) ,jointBid,if_pos hw]

end Wits.Gaussian.Local.Chain
end
end
