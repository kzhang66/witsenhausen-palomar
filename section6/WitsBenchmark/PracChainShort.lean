/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainGG

@[expose] public section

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

def shortFee (u v : Vertex) : ℕ :=
  match u.kind,v.kind with
  | .coarse i,.coarse j => twoD u v i j
  | .fine _ _,.coarse j => gdFee u v j
  | .coarse i,.fine _ _ => dgFee u v i
  | .fine _ _,.fine _ _ => baseline (betweenSet u v) 45000000 + pairFee u v

theorem no_extra (hp : Consecutive S a z) (hq : ¬ qualify h a z) :
    allowance S h z t=0 := by rw [on_edge hp,edgeError,dif_neg hq]

theorem left_red {i : Fin 19} (hp : Consecutive S a z)
    (hu : labelAt S h t a u) (hi : u.kind = .coarse i) :
    outShare h a u=0 ∧ allowance S h z t=0 := by
  refine ⟨by simp [outShare,share,hi],no_extra hp ?_⟩
  exact fun hq => not_lt.mpr (d_rows hu hi).1 hq.1

theorem right_red {j : Fin 19} (hp : Consecutive S a z)
    (hv : labelAt S h t z v) (hj : v.kind = .coarse j) :
    inShare h z v=0 ∧ allowance S h z t=0 := by
  refine ⟨by simp [inShare,share,hj],no_extra hp ?_⟩
  exact fun hq => not_lt.mpr (d_rows hv hj).1 hq.2.1

theorem short_paid (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hS : CompleteCenters S (R h)) (hp : Consecutive S a z) (ht : t ∈ Ico (0:ℝ) 1)
    (hu : labelAt S h t a u) (hv : labelAt S h t z v)
    (he : legal u v) (hs : coord v-coord u < 200) :
    feeMass (shortFee u v) ≤ siteBill S h t (betweenSet u v)+
      outShare h a u+inShare h z v+allowance S h z t := by
  unfold shortFee
  cases hi : u.kind with
  | coarse i =>
    obtain ⟨h1,h2⟩ := left_red hp hu hi
    rw [h1,h2,add_zero,add_zero]
    cases hj : v.kind with
    | coarse j =>
      rw [(right_red hp hv hj).1,add_zero]
      exact group_DD hp ht hu hv hi hj
    | fine l r => exact d_g hc hb hh hp ht hu hv he hs hi hj
  | fine L l =>
    cases hj : v.kind with
    | coarse j =>
      obtain ⟨h1,h2⟩ := right_red hp hv hj
      rw [h1,h2,add_zero,add_zero]
      exact g_d hc hb hh hp ht hu hv he hs hi hj
    | fine r U =>
      have hl := (separation hc hm hb hh ((hS _).mp hp.1).1 ((hS _).mp hp.2.1).1 hp.2.2.1.ne').2.2
        (green_rows hu hi).1 (green_rows hv hj).1
      rw [abs_of_pos (sub_pos.mpr hp.2.2.1)] at hl
      have h0 : z-a < 8 := close_edge hs (by rw [hu.1,hv.1];exact gap_error a z t)
      have hq : qualify h a z := ⟨(green_rows hu hi).1,(green_rows hv hj).1,hl.le,h0⟩
      have he' := reserve_pair hp ht hu hv hi hj hq
      rw [if_pos hs] at he'
      have hf : feeMass (baseline (betweenSet u v) 45000000) ≤ siteBill S h t (betweenSet u v) := by
        apply le_trans (flat_payment _ _)
        apply budget_le (fun i _ => cash_pos i)
        intro k hk
        rw [both_green hp ht hu hv hi hj h0.le hk]
        norm_num [feeCost]
      simp only [add_mass]
      linarith only [he',hf]

end Wits.Gaussian.Local.Chain
