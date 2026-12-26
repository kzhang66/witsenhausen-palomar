/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowScore

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def speedCap (R B q : ℝ) := (R+|q|)*scoreK R + 4*R^3*B

theorem one_cell_speed (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : Window C f R t) {B b : ℝ} (hb : |b| ≤ R) (i : ι)
    (he : AtEnds C f i B t) (y q : ℝ) :
    |((C i).q-q)*slab (C i) (score (C i) f y q b) t +
      traceTerm (C i) (inside (C i) f y q b) t| ≤
    speedCap R B q * (1+|y+t*q|) * total C f (y+t*q) 0 t := by
  obtain ⟨h₀,h₁,h₂,_⟩ := size_fields (h.bound i _ (left_mem_Icc.mpr (h.ordered i).le))
  have hr : 0 < R := by linarith [h.large]
  have hu := (abs_sub (C i).q q).trans (add_le_add h₀ le_rfl)
  have hl := end_abs hf hp h hb i he y q (Or.inl rfl)
  have hh := end_abs hf hp h hb i he y q (Or.inr rfl)
  have hi := score_integral hf hp h hb i y q
  rw [traceTerm]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_sub _ _)).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hu hi (abs_nonneg _) (by positivity))
    (add_le_add (mul_le_mul h₂ hh (abs_nonneg _) hr.le)
      (mul_le_mul h₁ hl (abs_nonneg _) hr.le))).trans_eq ?_
  unfold speedCap
  ring

theorem velocity_bound [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : Window C f R t) {B : ℝ} (he : ∀ i, AtEnds C f i B t) (y q : ℝ) :
    |H C f y q t| ≤ (Fintype.card ι:ℝ) * speedCap R B q * (1+|y+t*q|) := by
  have hp' := strictly_positive C hf hp y q t h.ordered
  have hb : |receiver C f y q t| ≤ R := by
    rw [(follow C f q y t).1]
    exact receiver_bound hf hp h _
  rw [H,abs_div,abs_of_pos hp',div_le_iff₀ hp',(follow C f q y t).2,numerator]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    one_cell_speed hf hp h hb j (he j) y q)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem velocity_local [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (q : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ a in 𝓝 t, (∀ j, left (C j) a < right (C j) a) ∧
      ∀ y, |receiver C f y q a| ≤ M ∧ |H C f y q a| ≤ M*(1+|y+a*q|) := by
  obtain ⟨K,δ,hd,hh⟩ := nearby C hf hs
  obtain ⟨B,_,he⟩ := every_end hf hp hs hc
  let L := (Fintype.card ι:ℝ)*speedCap K B q
  refine ⟨max K L,(hh t (Metric.mem_ball_self hd)).large.trans (le_max_left _ _),?_⟩
  filter_upwards [Metric.ball_mem_nhds t hd,he] with a ha ha'
  refine ⟨(hh a ha).ordered,fun y => ⟨?_,?_⟩⟩
  · rw [(follow C f q y a).1]
    exact (receiver_bound hf hp (hh a ha) (y+a*q)).trans (le_max_left _ _)
  · exact (velocity_bound hf hp (hh a ha) ha' y q).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Wits.Gaussian.V13.Flow
