/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracReflectedLeg

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 5500
open Sites
variable {s i j : ℕ}

def Payable (s : ℕ) (m n cost : ℝ) : Prop :=
  cost ≤ 0 ∨ ∃ j w k, cost ≤ blend s j w k ∧
    (VertexMix m n j w k ∨ VertexMix n m j w k)

def Covered (a b g m n : ℝ) (s : ℕ) (cost : ℝ) :=
  ∃ A : ℕ → ℝ, cost ≤ ∑ i ∈ Finset.range 4200, A i ∧
    ∀ i, i < 4200 → ∃ F : Leg a b g m n (point 4200 i) (point 4200 (i+1)),
      A i ≤ F.exactBill (gap s)

theorem zero_covered (hs : 88 ≤ s) (hS : s ≤ 200)
    (ha : gap (s-1) ≤ a) (hb : b ≤ gap (s+1)) (hg : g ∈ Icc a b)
    (hm : 0 < m) (hn : 0 < n) (hc : c ≤ 0) : Covered a b g m n s c := by
  have hv : VertexMix m n 255 1 (min m n) := by
    have he : (1-1:ℝ)*ratio 255+1*ratio (255+1) = 1 := by norm_num [ratio]
    have hp := lt_min hm hn
    rw [VertexMix,he,mul_one]
    exact ⟨⟨zero_le_one,le_rfl⟩,hp,min_le_left _ _,hp,min_le_right _ _⟩
  refine ⟨fun _ => 0,by simpa using hc,?_⟩
  intro i hi
  obtain ⟨F,hF⟩ := certified_leg hs hS hi ha hb hg hv
  apply Exists.intro F
  refine le_trans ?_ hF
  rw [line,sub_self,zero_mul,zero_add,one_mul,sample]
  have hh := amount_nonneg (cellPay false s 256 (255+1) 4200 i (factorG s 4200 i))
  exact mul_nonneg (lt_min hm hn).le (div_nonneg
    (mul_nonneg (mul_nonneg normal_lower.1 (pow_nonneg (gap_pos (show 0 < s by omega)).le _)) hh)
    (by positivity))

theorem covered (hs : 88 ≤ s) (hS : s ≤ 200)
    (ha : gap (s-1) ≤ a) (hb : b ≤ gap (s+1)) (hg : g ∈ Icc a b)
    (hm : 0 < m) (hn : 0 < n) (hc : Payable s m n c) : Covered a b g m n s c := by
  rcases hc with hh|⟨j,w,k,hk,hv|hv⟩
  · exact zero_covered hs hS ha hb hg hm hn hh
  · exact ⟨line s j w k,hk.trans (line_sum hv.1 hv.2.1.le s j),
      fun _ hi => certified_leg hs hS hi ha hb hg hv⟩
  refine ⟨fun i => line s j w k (reverseIndex i),?_,fun _ hi => reverse_leg hs hS hi ha hb hg hv⟩
  rw [reverse_4200 (line s j w k)]
  exact hk.trans (line_sum hv.1 hv.2.1.le s j)

theorem combined (hs : 88 ≤ s) (hS : s+1 ≤ 200) (hg : knot0 g = gap s)
    (hm : 0 < m) (hn : 0 < n) (F : ℝ → ℝ)
    (h1 : Payable s m n (F (gap s))) (h2 : Payable (s+1) m n (F (gap (s+1)))) :
    ∃ A B, Supports 4200 (knot0 g) (knot0 g+0.04) g m n A B ∧
      F (knot0 g) ≤ ∑ i ∈ Finset.range 4200, A i ∧
      F (knot0 g+0.04) ≤ ∑ i ∈ Finset.range 4200, B i := by
  have hx := fit_knots hg
  have h3 : gap (s-1) ≤ gap s := by rw [step_down (by omega)];linarith
  have h4 : gap (s+1) ≤ gap (s+1+1) := by rw [step_up (s+1)];linarith
  obtain ⟨A,hA,ha⟩ := covered hs (by omega) h3 le_rfl hx hm hn h1
  obtain ⟨B,hB,hb⟩ := covered (by omega : 88 ≤ s+1) hS (by rw [Nat.add_sub_cancel]) h4 hx hm hn h2
  rw [hg,← step_up]
  refine ⟨A,B,?_,hA,hB⟩
  intro i hi
  obtain ⟨P,hp⟩ := ha i hi
  obtain ⟨Q,hq⟩ := hb i hi
  exact ⟨P,Q,hp,hq⟩

end Wits.Gaussian.Local.Table
