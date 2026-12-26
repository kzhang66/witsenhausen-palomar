/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracChainOppCost

@[expose] public section

/-! ### PracChainMirrorShort -/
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

variable {U W : Finset ℤ}

theorem mixed_flip (hs : paired U W) (i j : ℤ) (r s n : ℕ) :
    mixedPrice U (-i) (-j) r s n=mixedPrice W i j r s n := by
  have hl : ∑ k ∈ U, lowNat (-j) r k=∑ k ∈ W, lowNat j r k :=
    reverse_sum hs _ _ (fun k => low_flip j k r)
  have hh : ∑ k ∈ U, highNat (-i) (-j) r k=∑ k ∈ W, highNat i j r k :=
    reverse_sum hs _ _ (fun k => high_flip i j k r)
  simp only [mixedPrice,hl,hh]

theorem red_flip (u v : Vertex) (i j : Fin 19) : twoD (mirror v) (mirror u) j i=twoD u v i j := by
  rw [twoD,twoD,mirror_at,mirror_at]
  exact reverse_sum (intervals_reverse u v) _ _ (fun k => by rw [low_flip,low_flip,min_comm])

theorem pair_flip (u v : Vertex) : pairFee (mirror v) (mirror u)=pairFee u v := by
  rw [pairFee,pairFee,mirror_at,mirror_at,neg_sub_neg,mass_mirror,mass_mirror,
    Route.charge,Route.charge,max_comm,min_comm]

theorem short_flip (u v : Vertex) : shortFee (mirror v) (mirror u)=shortFee u v := by
  rw [shortFee,shortFee,kind_mirror,kind_mirror]
  cases u.kind with
  | coarse i =>
    cases v.kind with
    | coarse j => exact red_flip u v i j
    | fine l r =>
      change gdFee _ _ i=dgFee _ _ i
      rw [gdFee,dgFee,mirror_at,mirror_at,neg_sub_neg,mass_mirror,mixed_flip (intervals_reverse u v)]
  | fine l r =>
    cases v.kind with
    | coarse j =>
      change dgFee _ _ j=gdFee _ _ j
      rw [dgFee,gdFee,mirror_at,mirror_at,neg_sub_neg,mass_mirror,mixed_flip (intervals_reverse u v)]
    | fine i j =>
      simp only [reverseState,base_flip (intervals_reverse u v),pair_flip]

end Wits.Gaussian.Local.Chain
end
end

/-! ### PracChainMirrorTail -/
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

variable {U W : Finset ℤ}

theorem fringe_flip (hs : paired U W) (v : Vertex) : paired (fringe U (mirror v)) (fringe W v) := by
  intro i
  rw [fringe,fringe,Finset.mem_filter,Finset.mem_filter,mirror_at,dist_mirror,hs i]

theorem regular_flip (hs : paired U W) : regular U=regular W := by
  unfold regular budget
  exact reverse_sum hs _ _ (fun i => by rw [cash,cash,reversed_weight])

theorem tail_flip (hs : paired U W) (v : Vertex) : tailCost U (mirror v)=tailCost W v := by
  rw [tailCost,tailCost,kind_mirror]
  cases v.kind with
  | coarse j =>
    simp only [reverseState,mirror_at]
    exact reverse_sum hs _ _ (fun k => by rw [dist_mirror,low_flip,cash,cash,reversed_weight])
  | fine l r => simp only [reverseState,regular_flip hs,end_flip (fringe_flip hs v)]

theorem fringe_twice (U : Finset ℤ) (v : Vertex) : fringe (fringe U v) v=fringe U v := by
  ext i
  simp only [fringe,Finset.mem_filter,and_assoc,and_self]

theorem rebate (U : Finset ℤ) (v : Vertex) :
    tailCost U v = regular U + (tailCost (fringe U v) v - regular (fringe U v)) := by
  cases he : v.kind with
  | fine l r =>
    simp only [tailCost,he,fringe_twice];ring
  | coarse j =>
    have hs : fringe U v ⊆ U := Finset.filter_subset _ _
    let F (k : ℤ) := if |k-coord v| ≤ 99 then feeMass (lowNat (coord v) (16+j.val) k) else cash k*0.35
    let G (k : ℤ) := cash k*0.35
    have h1 := Finset.sum_sdiff hs (f:=F)
    have h2 := Finset.sum_sdiff hs (f:=G)
    have hh : ∑ i ∈ U \ fringe U v, F i = ∑ i ∈ U \ fringe U v, G i := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hl,hn⟩ := Finset.mem_sdiff.mp hk
      have he' : ¬ |k-coord v| ≤ 99 := fun hd => hn (Finset.mem_filter.mpr ⟨hl,hd⟩)
      exact if_neg he'
    simp only [tailCost,he]
    change ∑ i ∈ U, F i = (∑ i ∈ U, G i) + ((∑ i ∈ fringe U v, F i) - ∑ i ∈ fringe U v, G i)
    linarith only [h1,h2,hh]

end Wits.Gaussian.Local.Chain
end
end
