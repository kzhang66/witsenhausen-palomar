/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracChainVertex

@[expose] public section

/-! ### PracChainMiddleD -/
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

variable {i j : Fin 19} {k : ℤ}

theorem coarse_quote (hv : labelAt S h t z v) (he : v.kind = .coarse j) (k : ℤ) :
    selected h z (site k) t = red (coord v) (16+j.val) k := by
  obtain ⟨hd,hb⟩ := d_rows hv he
  exact red_signal hd (by omega) hv.1 _

def twoD (u v : Vertex) (i j : Fin 19) :=
  ∑ l ∈ betweenSet u v, min (lowNat (coord u) (16+i.val) l) (lowNat (coord v) (16+j.val) l)

theorem group_DD (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1)
    (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (he : u.kind = .coarse i) (hf : v.kind = .coarse j) :
    feeMass (twoD u v i j) ≤ siteBill S h t (betweenSet u v) := by
  rw [twoD,cash_sum,siteBill,budget]
  apply Finset.sum_le_sum
  intro k hk
  have ht' := along_block hu.1 hv.1 ht hk
  refine le_trans (both_red (show 16+i.val ≤ 35 by omega) (show 16+j.val ≤ 35 by omega) _ _ _)
    (mul_le_mul_of_nonneg_left ?_ (cash_pos k))
  rw [quotes,in_middle hp ht'.1 ht'.2,jointBid]
  split
  · rw [coarse_quote hu he];exact (min_le_left _ _).trans (min_le_left _ _)
  split
  · rw [coarse_quote hv hf];exact (min_le_right _ _).trans (min_le_left _ _)
  exact ((min_le_left _ _).trans (min_le_right _ _)).trans (spare_bounds _ _ _ _).1

end Wits.Gaussian.Local.Chain
end
end

/-! ### PracChainSides -/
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

variable {k : ℤ} {l r : Fin 51}

theorem miss_right (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1)
    (hu : labelAt S h t a u) (he : u.kind = .fine l r)
    (hk : hi u < k) : ¬takes h a z (site k) := by
  intro hx
  have hl : a < site k := (no_cross a ht).2 (by rw [← hu.1];exact (surrounding u).2.2.1.trans_lt hk)
  have ht' : territory h a (predC S a) (succC S a) (site k) := by
    rw [territory,face,if_neg (not_lt.mpr hl.le),(both_links hp).2]
    exact hx
  exact (not_le.mpr hk) (Finset.mem_Icc.mp ((matches_green hu he k).mpr ht')).2

theorem miss_left (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1)
    (hv : labelAt S h t z v) (hf : v.kind = .fine l r)
    (hk : k < lo v) : ¬takes h z a (site k) := by
  intro hx
  have hl : site k < z := (no_cross z ht).1 (by rw [← hv.1];exact hk.trans_le (surrounding v).2.1)
  have ht' : territory h z (predC S z) (succC S z) (site k) := by
    rw [territory,face,if_pos hl,(both_links hp).1]
    exact hx
  exact (not_le.mpr hk) (Finset.mem_Icc.mp ((matches_green hv hf k).mpr ht')).1

theorem bid_between (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1)
    (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (hk : k ∈ betweenSet u v) :
    quotes S h k = jointBid h a z (site k) := by
  have hh := along_block hu.1 hv.1 ht hk
  exact in_middle hp hh.1 hh.2

theorem correct_gap (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (he : legal u v) : |z-a-gap (coord v-coord u).toNat| ≤ 0.04 := by
  have hd : 0 ≤ coord v-coord u := by have := he.1;omega
  have hb : gap (coord v-coord u).toNat=site (coord v-coord u) := by
    rw [gap,site,← Int.cast_natCast,Int.toNat_of_nonneg hd];ring
  rw [hb,hu.1,hv.1,abs_sub_comm]
  exact (gap_error a z t).le

end Wits.Gaussian.Local.Chain
end
end

/-! ### PracChainSum_T -/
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

set_option maxRecDepth 6000
def through (S : Finset ℝ) (h : ℝ → ℝ) (t : ℝ) (k : ℤ) :=
  siteBill S h t (Numbers.window.filter fun j => j ≤ k)
def untilFirst (v : Vertex) := Finset.Ico (-800:ℤ) (lo v)
def beyondLast (v : Vertex) := Finset.Ioc (hi v) (800:ℤ)

theorem window_agrees (i : ℤ) (hi : i ∈ Numbers.window) : cash i = scaled i := by
  rw [cash,pointMass,if_pos hi];rfl

theorem extend_sum {l r : ℤ} (hr : l ≤ r) (S : Finset ℝ) (h : ℝ → ℝ) (t : ℝ) :
    through S h t l + siteBill S h t (Finset.Ioc l r) = through S h t r := by
  let A := Numbers.window.filter fun i => i ≤ l
  let B := Numbers.window ∩ Finset.Ioc l r
  have hu : Numbers.window.filter (fun i => i ≤ r) = A ∪ B := by
    ext i
    simp only [A,B,Finset.mem_filter,Finset.mem_union,Finset.mem_inter,Finset.mem_Ioc]
    constructor
    · rintro ⟨hi,ht⟩
      rcases le_or_gt i l with h|h
      · exact .inl ⟨hi,h⟩
      exact .inr ⟨hi,h,ht⟩
    rintro (⟨hi,hl⟩|⟨hi,_,ht⟩)
    · exact ⟨hi,hl.trans hr⟩
    exact ⟨hi,ht⟩
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i ha hb
    exact not_le.mpr (Finset.mem_Ioc.mp (Finset.mem_inter.mp hb).2).1 (Finset.mem_filter.mp ha).2
  have he : siteBill S h t B = siteBill S h t (Finset.Ioc l r) := by
    unfold siteBill budget B
    refine Finset.sum_subset Finset.inter_subset_right ?_
    intro i hi hn
    have hp : i ∉ Numbers.window := fun hm => hn (Finset.mem_inter.mpr ⟨hm,hi⟩)
    simp [cash,pointMass,hp,feeMass]
  rw [← he,through,through,hu]
  unfold siteBill budget
  rw [Finset.sum_union hd]

theorem coord_bounds (v : Vertex) : -800 ≤ lo v ∧ hi v ≤ 800 := by
  have h1 : -600 ≤ coord v ∧ coord v ≤ 600 := by unfold coord;omega
  have := surrounding v
  omega

theorem block_equal (v : Vertex) :
    through S h t (lo v-1) + siteBill S h t (occupied v) = through S h t (hi v) := by
  have he : occupied v=Finset.Ioc (lo v-1) (hi v) := by
    ext i;rw [occupied,Finset.mem_Icc,Finset.mem_Ioc];omega
  rw [he]
  exact extend_sum (by have := surrounding v;omega) _ _ _

theorem gap_equal (he : legal u v) :
    through S h t (hi u) + siteBill S h t (betweenSet u v) = through S h t (lo v-1) := by
  have hh : betweenSet u v=Finset.Ioc (hi u) (lo v-1) := by
    ext i;rw [betweenSet,Finset.mem_Ioo,Finset.mem_Ioc];omega
  rw [hh]
  exact extend_sum (by have := separated_blocks he;omega) _ _ _

theorem first_equal (v : Vertex) : siteBill S h t (untilFirst v) = through S h t (lo v-1) := by
  have he : untilFirst v=Finset.Ioc (-801:ℤ) (lo v-1) := by
    ext i;rw [untilFirst,Finset.mem_Ico,Finset.mem_Ioc];omega
  have hh := extend_sum (show (-801:ℤ) ≤ lo v-1 by have := coord_bounds v;omega) S h t
  have hz : Numbers.window.filter (fun i => i ≤ -801) = ∅ := by
    ext i;simp [Numbers.window];omega
  rw [through,hz,siteBill,budget,Finset.sum_empty,zero_add] at hh
  rw [he];exact hh

theorem final_equal (v : Vertex) :
    through S h t (hi v) + siteBill S h t (beyondLast v) =
      total Numbers.window scaled (quotes S h) t := by
  rw [beyondLast,extend_sum (coord_bounds v).2,through]
  have he : Numbers.window.filter (fun j : ℤ => j ≤ 800) = Numbers.window := by
    apply Finset.filter_true_of_mem
    intro i hi
    have := Finset.mem_Icc.mp hi
    omega
  rw [he,siteBill,budget,total]
  exact Finset.sum_congr rfl fun i hi =>
    congrArg (fun x => x*quotes S h i t) (window_agrees i hi)

end Wits.Gaussian.Local.Chain
end
end
