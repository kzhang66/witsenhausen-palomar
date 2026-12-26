/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoCost
public import WitsBenchmark.V14GeoLowerH

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {θ A Q : ℝ}

theorem past_total (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : 0 ≤ Q) (hw : Windows T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) (hh : 2 ≤ θ*y) :
    (∫ x in Iic a, fee T (a+q) (a+z) (a+θ) x ∂p.source)/tail p (a+q)
      ≤ θ^2*(150*bell (y+5.59)/tail p (A+Q) + weight p A Q (-4.1) 0*bell y) := by
  have hd : Disjoint (Iic (a+(-4.1))) (Ioc (a+(-4.1)) a) :=
    disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx hy.1)
  have hu : Iic a = Iic (a+(-4.1)) ∪ Ioc (a+(-4.1)) a := by
    ext x
    simp only [mem_union,mem_Iic,mem_Ioc]
    constructor
    · intro h
      rcases le_or_gt x (a+(-4.1)) with hx|hx
      · exact Or.inl hx
      exact Or.inr ⟨hx,h⟩
    rintro (h|⟨_,h⟩) <;> linarith
  have hi := fee_int ht (a+q) (a+z) (a+θ)
  rw [hu,setIntegral_union hd measurableSet_Ioc hi.integrableOn hi.integrableOn,add_div,mul_add]
  apply add_le_add
  · have hs : tail p (A+Q) ≤ tail p (a+q) := measureReal_mono (Ioi_subset_Ioi (by linarith))
    have hn : 0 ≤ θ^2*(150*bell (y+5.59)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (phi_pos 0 _).le)
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (old_cost ht hw hy hc hθ hh) (tpos p _).le).trans
      (div_le_div_of_nonneg_left hn (tpos p _) hs)
  have hb := block_mono (L:=-4.1) hp ha hq hQ
  rw [add_zero,add_zero] at hb
  have hp' := div_le_div_of_nonneg_right (recent_cost ht hw hy hc hθ hh) (tpos p (a+q)).le
  rw [weight_eq p A Q (by norm_num : (-4.1:ℝ) ≤ 0),add_zero]
  have hn : 0 ≤ θ^2*bell y := mul_nonneg (sq_nonneg _) (phi_pos 0 _).le
  refine hp'.trans ?_
  convert mul_le_mul_of_nonneg_right hb hn using 1 <;> ring

theorem retained_cost (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 4.2) (hw : Windows T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) (hh : 2 ≤ θ*y) :
    Packet.P p.source (Iic (a+q)) T (a+z) *
      (a+θ-Packet.H p.source (Iic (a+q)) T (a+z))^2 ≤ θ^2*envelope p A Q y := by
  apply le_trans (conditional_jensen ht _ _ _)
  have hi := fee_int ht (a+q) (a+z) (a+θ)
  rw [← integral_add_compl (s:=Iic a) measurableSet_Iic hi,compl_Iic,add_div,envelope_sum,mul_add]
  exact add_le_add (past_total ht hp ha hq hQ.1 hw hy hc hθ hh)
    (active_total ht hp ha hq hQ hw hy hc hθ)

theorem sharp_mix {P H : ℝ} (hp : 0 < P) (hq : 0 < q)
    (ha : 0 < A) (hb : q ≤ B) (hθ : θ = v*B/(A+B))
    (hh : P*(a+θ-H)^2 ≤ θ^2*A) :
    harm P q*(a+v-H)^2 ≤ v^2 * harm A B := by
  have h1 := Packet.square P q H (a+v) (a+θ) hp hq.le
  have h2 := mul_nonneg (add_pos hp hq).le (sq_nonneg (a+θ-mean P q H (a+v)))
  have h3 := mul_le_mul_of_nonneg_right hb (sq_nonneg (v-θ))
  have h4 : θ^2*A+(v-θ)^2*B = v^2*harm A B := by rw [hθ,mixed_square ha (hq.le.trans hb)]
  linarith only [h1,h2,h3,h4,hh]

end Wits.Gaussian.V14.Geo
