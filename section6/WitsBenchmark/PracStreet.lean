/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracConsecutive

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

def owns (h : ℝ → ℝ) (a x : ℝ) (o : Option ℝ) : Prop := match o with
  | none => bid h a x ≤ restraint h a x
  | some z => takes h a z x

def Neighbor (h : ℝ → ℝ) (a : ℝ) (o : Option ℝ) : Prop := match o with
  | none => True
  | some z => Center (R h) z ∧ z ≠ a

variable {o L U : Option ℝ}

theorem near_owns (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) (ho : Neighbor h a o)
    (hx : |x-a| ≤ if R h a < 0.16 then (1.60:ℝ) else 0.04) :
    owns h a x o := by
  cases o with
  | none => exact ray_near (accounted hc hb hg a).2.1 ha hx
  | some z => exact takes_close hc hm hb hg ha ho.1 ho.2 hx

theorem far_not (hw : 0 ≤ balance h a) (hG : R h a < 0.16)
    (hx : owns h a x o) : |x-a| < 3.45 := by
  cases o with
  | none => exact g_distance hw hG (le_trans hx (restraint_bounds _ _ _).2)
  | some z => exact takes_distance hw hG hx

def face (a x : ℝ) (L U : Option ℝ) := if x < a then L else U
def territory (h : ℝ → ℝ) (a : ℝ) (L U : Option ℝ) (x : ℝ) := owns h a x (face a x L U)

structure Street (h : ℝ → ℝ) (a : ℝ) (L U : Option ℝ) : Prop where
  left : Neighbor h a L
  right : Neighbor h a U
  smaller : ∀ z, L = some z → z < a
  larger : ∀ z, U = some z → a < z

theorem Street.neighbor (st : Street h a L U) (x : ℝ) : Neighbor h a (face a x L U) := by
  unfold face;split
  · exact st.left
  exact st.right

theorem Street.direction (st : Street h a L U) (he : face a x L U = some z) :
    (x < a ∧ z < a) ∨ (a ≤ x ∧ a < z) := by
  unfold face at he
  split at he
  next ht => exact .inl ⟨ht,st.smaller z he⟩
  next ht => exact .inr ⟨le_of_not_gt ht,st.larger z he⟩

structure Block (a : ℝ) (P : ℝ → Prop) : Prop where
  contains : ∀ {x}, |x-a| ≤ 1.60 → P x
  radius : ∀ {x}, P x → |x-a| < 3.45
  interval : ∀ {x y}, P x → y ∈ uIcc a x → P y

theorem g_block (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) (st : Street h a L U)
    (hG : R h a < 0.16) : Block a (territory h a L U) := by
  have hw := (accounted hc hb hg a).1
  have hh (x : ℝ) (hx : |x-a| ≤ 1.60) : territory h a L U x :=
    near_owns hc hm hb hg ha (st.neighbor x) (by rw [if_pos hG];exact hx)
  refine ⟨fun {x} => hh x,fun hx => far_not hw hG hx,?_⟩
  intro x y hx hy
  by_cases hya : y = a
  · apply hh;rw [hya];norm_num
  have hd := far_not hw hG hx
  have he : face a y L U = face a x L U := by
    unfold face
    obtain ⟨_,h1,h2⟩ := ray_geometry hy
    by_cases hxa : x < a
    · rw [if_pos hxa,if_pos (lt_of_le_of_ne (h2 hxa.le) hya)]
    rw [if_neg hxa,if_neg (not_lt_of_ge (h1 (le_of_not_gt hxa)))]
  unfold territory at hx ⊢
  rw [he]
  have hn := st.neighbor x
  cases ho : face a x L U with
  | none =>
    rw [ho] at hx
    exact ray_consecutive hw hG hx hy
  | some z =>
    rw [ho] at hx hn
    have hs := (separation hc hm hb hg ha hn.1 hn.2).2.1 hG
    have hi : x ∈ uIcc a z := by
      rw [mem_uIcc]
      rcases st.direction ho with ⟨hr,ht⟩|⟨hr,ht⟩
      · rw [abs_of_neg (sub_neg.mpr ht)] at hs
        exact .inr ⟨by linarith [(abs_lt.mp hd).1],hr.le⟩
      rw [abs_of_pos (sub_pos.mpr ht)] at hs
      exact .inl ⟨hr,by linarith [(abs_lt.mp hd).2]⟩
    exact consecutive hw (accounted hc hb hg z).1 hG hn.1 hx hi hy

end Wits.Gaussian.Local.Sites
