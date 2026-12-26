/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracChainEnds

@[expose] public section

/-! ### PracChainGuard -/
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

variable {U : Finset ℤ}

theorem tail_bill (ht : t ∈ Ico (0:ℝ) 1) (hv : labelAt S h t a v)
    (hp : outlet U S h t a v) (hw : 0 ≤ w) (hf : ∀ k ∈ U, Sites.Facing h a (site k) w) :
    tailCost U v ≤ siteBill S h t U + share a v*w := by
  cases he : v.kind with
  | coarse j =>
    simpa only [share,he,zero_mul,add_zero] using coarse_tail hp he
  | fine l r =>
    let W := fringe U v
    have hh := hp.1 _ _ he
    have hs : W ⊆ U := Finset.filter_subset _ _
    have hi : |site (coord v)-a| < 0.04 := hv.1.symm ▸ index_dist a ht
    have hr (k : ℤ) (hk : k ∈ W) : |k-coord v| ≤ 99 := (Finset.mem_filter.mp hk).2
    rw [tailCost,he]
    exact larger_set hs (fun k hk => (restraint_bounds h a _).1.trans (hh k hk))
      (ending_budget (green_rows hv he).1 hi (fun _ hk => hf _ (hs hk)) hr
        (fun _ hk => hh _ (hs hk)) (share_bound ht hv) hw)

theorem tail_high {l r : Fin 51} (he : v.kind = .fine l r)
    (hp : ∀ k ∈ U, 0.45 ≤ quotes S h k t) :
    tailCost U v ≤ siteBill S h t U := by
  have hs : fringe U v ⊆ U := Finset.filter_subset _ _
  have hh (k : ℤ) (hk : k ∈ fringe U v) : |k-coord v| ≤ 99 := (Finset.mem_filter.mp hk).2
  have hx := (pay_from_H (massKey v) hh).trans (budget_le (fun k _ => cash_pos k)
    (fun k hk => hp k (hs hk)))
  rw [tailCost,he]
  exact (larger_set (y:=0) hs (fun k hk => (by norm_num : (0.35:ℝ) ≤ 0.45).trans (hp k hk))
    (by rw [add_zero];exact hx)).trans_eq (add_zero _)

theorem out_far (ht : t ∈ Ico (0:ℝ) 1) (hv : labelAt S h t a v)
    {k : ℤ} (hk : 99 < |k-coord v|) : 3.96 < |site k-a| := by
  have hi := index_dist a ht
  rw [← hv.1] at hi
  have he : |site k-site (coord v)| = 0.04*(↑|k-coord v|:ℝ) := by
    rw [site,site,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.04),Int.cast_abs,Int.cast_sub]
  have hh := abs_sub_le (site k) a (site (coord v))
  rw [he,abs_sub_comm a (site (coord v))] at hh
  have hk' : (100:ℝ) ≤ (↑|k-coord v|:ℝ) := by exact_mod_cast (show 100 ≤ |k-coord v| by omega)
  linarith

end Wits.Gaussian.Local.Chain
end
end

/-! ### PracChainRays -/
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

variable {U : Finset ℤ}

theorem outside_uses (hv : labelAt S h t a v)
    (hx : ∀ k ∈ U, quotes S h k = outsideBid h a (site k))
    (hd : ∀ l r, v.kind = .fine l r → ∀ k ∈ U, ¬ (bid h a (site k) ≤ restraint h a (site k))) :
    outlet U S h t a v := by
  constructor
  · intro l r he k hk
    rw [hx k hk,outsideBid,if_neg (hd _ _ he k hk)]
  intro j he k hk
  rw [hx k hk,outsideBid]
  split
  · exact .inl (coarse_quote hv he _)
  exact .inr (restraint_bounds h a _).1

theorem first_outlet (ha : a ∈ S) (hp : predC S a=none) (ht : t ∈ Ico (0:ℝ) 1)
    (hv : labelAt S h t a v) : outlet (untilFirst v) S h t a v := by
  have hz (k : ℤ) (hk : k ∈ untilFirst v) : site k < a := by
    apply (no_cross a ht).1
    rw [← hv.1]
    exact (Finset.mem_Ico.mp hk).2.trans_le (surrounding v).2.1
  apply outside_uses hv (fun _ hk => left_of_all ha hp (hz _ hk))
  intro l r he k hk hh
  have hh' : territory h a (predC S a) (succC S a) (site k) := by
    rw [territory,face,if_pos (hz _ hk),hp]
    exact hh
  exact (not_le.mpr (Finset.mem_Ico.mp hk).2) (Finset.mem_Icc.mp ((matches_green hv he k).mpr hh')).1

theorem last_outlet (ha : a ∈ S) (hp : succC S a=none) (ht : t ∈ Ico (0:ℝ) 1)
    (hv : labelAt S h t a v) : outlet (beyondLast v) S h t a v := by
  have hz (k : ℤ) (hk : k ∈ beyondLast v) : a < site k := by
    apply (no_cross a ht).2
    rw [← hv.1]
    exact (surrounding v).2.2.1.trans_lt (Finset.mem_Ioc.mp hk).1
  apply outside_uses hv (fun _ hk => right_of_all ha hp (hz _ hk))
  intro l r he k hk hh
  have hh' : territory h a (predC S a) (succC S a) (site k) := by
    rw [territory,face,if_neg (not_lt.mpr (hz _ hk).le),hp]
    exact hh
  exact (not_le.mpr (Finset.mem_Ioc.mp hk).1) (Finset.mem_Icc.mp ((matches_green hv he k).mpr hh')).2

end Wits.Gaussian.Local.Chain
end
end
