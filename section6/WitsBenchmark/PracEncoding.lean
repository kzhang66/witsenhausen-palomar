/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRecursion
public import WitsBenchmark.PracEdgeIndex

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Route
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

def retained (h : ℝ → ℝ) := {a | Center (R h) a ∧ |a| ≤ 24}

theorem in_range (ha : |a| ≤ 24) (ht : t ∈ Ico (0:ℝ) 1) : index a t ∈ Icc (-600:ℤ) 600 := by
  have he := abs_lt.mp (index_dist a ht)
  unfold site at he
  have h1 : (-601:ℝ) < index a t := by linarith only [he.1,(abs_le.mp ha).1]
  have h2 : (index a t:ℝ) < 601 := by linarith only [he.2,(abs_le.mp ha).2]
  have hh : (-601:ℤ) < index a t := by exact_mod_cast h1
  have hh' : index a t < 601 := by exact_mod_cast h2
  exact ⟨by omega,by omega⟩

theorem ordered_indices (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (t : ℝ) : StrictMonoOn (fun a => index a t) (retained h) := by
  intro a ha z hz haz
  have hu := (true_edge hc hm hb hg ha.1 hz.1 haz t).1
  change index a t < index z t
  omega

theorem finite_set (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) : (retained h).Finite := by
  have hs : (fun a => index a 0) '' retained h ⊆ Icc (-600:ℤ) 600 := by
    rintro _ ⟨a,ha,rfl⟩
    exact in_range ha.2 ⟨le_rfl,zero_lt_one⟩
  exact ((finite_Icc _ _).subset hs).of_finite_image (ordered_indices hc hm hb hg 0).injOn

def Encoded (h : ℝ → ℝ) (a : ℝ) (L U : Option ℝ) (t : ℝ) (s : State) : Prop :=
  match s with
  | .coarse r => 0.16 ≤ R h a ∧ ⌊100*R h a⌋ = (r.val:ℤ)+16
  | .fine l r => R h a < 0.16 ∧ Counts (territory h a L U) (index a t) (l.val+38) (r.val+38)

theorem vertex_state (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : a ∈ retained h) (ht : t ∈ Ico (0:ℝ) 1)
    {L U : Option ℝ} (st : Street h a L U) :
    ∃ v : Vertex, (v.coord.val:ℤ)=index a t+600 ∧ Encoded h a L U t v.kind := by
  obtain ⟨h1,h2⟩ := in_range ha.2 ht
  let i : Fin 1201 := ⟨(index a t+600).toNat,by omega⟩
  have hi : (i.val:ℤ) = index a t+600 := by simp only [i];omega
  rcases lt_or_ge (R h a) 0.16 with hG|hD
  · obtain ⟨l,r,hh⟩ := actual_counts hc hm hb hg ha.1 st hG ht
    have hsave := hh
    obtain ⟨hl,hl',hr,hr',_⟩ := hh
    let l' : Fin 51 := ⟨(l-38).toNat,by omega⟩
    let r' : Fin 51 := ⟨(r-38).toNat,by omega⟩
    refine ⟨⟨i,.fine l' r'⟩,hi,hG,?_⟩
    simp only [l',r',show (((l-38).toNat:ℤ)+38) = l by omega,
      show (((r-38).toNat:ℤ)+38) = r by omega]
    exact hsave
  have h3 : (16:ℤ) ≤ ⌊100*R h a⌋ := Int.le_floor.mpr (by norm_num;linarith)
  have h4 : ⌊100*R h a⌋ < 35 := Int.floor_lt.mpr (by norm_num;linarith only [ha.1.1])
  exact ⟨⟨i,.coarse ⟨(⌊100*R h a⌋-16).toNat,by omega⟩⟩,hi,hD,by simp only;omega⟩

end Wits.Gaussian.Local.Route
