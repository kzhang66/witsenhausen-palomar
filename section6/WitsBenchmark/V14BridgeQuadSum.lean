/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeQuadArea

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
variable {s : Bool} {j : Col} {a b x y : ℝ} {l w : ℕ}

theorem loose_piece (h : guard s (point l w) = true)
    (hd : Ioc (grid l) (grid (l+w)) ⊆ domain s)
    (hx : grid l ≤ x) (hxy : x ≤ y) (hy : y ≤ grid (l+w)) (j : Col) :
    sumOn s j x y ≤ (loose (integrand s j (point l w)) w:ℝ) := by
  let v := integrand s j (point l w)
  let C : ℝ := max 0 ((v.a:ℝ)+(|(v.b:ℝ)|+v.r))
  have hb (z) (hz : z ∈ Ioc x y) : (S:ℝ)*excess s j z ≤ C := by
    have hh : z ∈ Ioc (grid l) (grid (l+w)) := ⟨hx.trans_lt hz.1,hz.2.trans hy⟩
    have hv : (v.b:ℝ)*chart (grid l) (grid (l+w)) z ≤ |(v.b:ℝ)| :=
      (le_abs_self _).trans ((abs_mul ..).trans_le
        (mul_le_of_le_one_right (abs_nonneg _) (chart_limit hh)))
    exact (enc_le (j:=j) h hd hh).trans (le_max_of_le_right
      (by change (v.a:ℝ)+v.r+v.b*chart _ _ z ≤ _;linarith only [hv]))
  have hm : (∫ z in Ioc x y, (S:ℝ)*excess s j z) ≤ ∫ _ in Ioc x y, C :=
    setIntegral_mono_on (continuous_const.mul (excess_cont s j)).integrableOn_Ioc
      continuous_const.integrableOn_Ioc measurableSet_Ioc hb
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hxy,smul_eq_mul] at hm
  have hh := hm.trans (mul_le_mul_of_nonneg_right (sub_le_sub hy hx)
    (show 0 ≤ C from le_max_left ..))
  rw [step] at hh
  refine (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 1000000)).trans_eq ?_
  change _ = (loose v w:ℝ)
  simp only [loose,Int.cast_mul,Int.cast_natCast,Int.cast_max,width,Int.cast_add,
    Int.cast_zero,Int.cast_abs,C]
  ring

theorem split (hx : x ≤ a) (hy : a ≤ y) :
    sumOn s j x y = sumOn s j x a + sumOn s j a y := by
  have hc : Continuous (fun z => (S:ℝ)*excess s j z) :=
    continuous_const.mul (excess_cont s j)
  rw [sumOn,sumOn,sumOn,←Ioc_union_Ioc_eq_Ioc hx hy,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hc.integrableOn_Ioc hc.integrableOn_Ioc,add_mul]

theorem mesh_sum (ws : List ℕ) (hh : check s l ws = true)
    (hd : Ioc (grid l) (grid (l+ws.sum)) ⊆ domain s) (j : Col) :
    sumOn s j (grid l) (grid (l+ws.sum)) ≤ (cost s j l ws:ℝ) := by
  induction ws generalizing l with
  | nil => simp [sumOn,cost]
  | cons w ws ih =>
    rw [check,Bool.and_eq_true] at hh
    rw [List.sum_cons,←Nat.add_assoc] at hd ⊢
    rw [cost,Int.cast_add,split (grid_le l w) (grid_le (l+w) ws.sum)]
    apply add_le_add
    · exact inner_piece hh.1 (Subset.trans (Ioc_subset_Ioc le_rfl (grid_le (l+w) ws.sum)) hd) j
    exact ih hh.2 (Subset.trans (Ioc_subset_Ioc (grid_le l w) le_rfl) hd)

theorem endpoints : ∀ s, L s ≤ A s ∧ A s ≤ B s ∧ B s ≤ R s ∧ A s+(widths s).sum = B s :=
  by decide +kernel

theorem domain_ends (s : Bool) : domain s = Icc (grid (L s)) (grid (R s)) := by
  cases s <;> norm_num [grid,domain,L,R]

theorem sum_bound (x y : ℝ) (hx : x ∈ Icc (grid (L s)) (grid (A s)))
    (hy : y ∈ Icc (grid (B s)) (grid (R s))) (hv : valid s = true) (j : Col) :
    sumOn s j x y ≤ (total s j:ℝ) := by
  obtain ⟨ha,hb,hc,he⟩ := endpoints s
  have hl : L s + (A s-L s) = A s := Nat.add_sub_of_le ha
  have hr : B s + (R s-B s) = R s := Nat.add_sub_of_le hc
  have hb' : grid (A s) ≤ grid (B s) := by
    rw [←he]
    exact grid_le (A s) (widths s).sum
  have ht : Ioc (grid (L s)) (grid (R s)) ⊆ domain s := by
    rw [domain_ends];exact Ioc_subset_Icc_self
  simp only [valid,Bool.and_eq_true] at hv
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hv
  rw [total,Int.cast_add,Int.cast_add,split (hx.2.trans hb') hy.1,split hx.2 hb']
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine loose_piece h₁ ?_ hx.1 hx.2 (by rw [hl]) j
    rw [hl]
    exact (Ioc_subset_Ioc le_rfl (hb'.trans (hy.1.trans hy.2))).trans ht
  · have hm := mesh_sum _ h₂ (by rw [he];exact
      (Ioc_subset_Ioc (hx.1.trans hx.2) (hy.1.trans hy.2)).trans ht) j
    rwa [he] at hm
  refine loose_piece h₃ ?_ le_rfl hy.1 (by rw [hr];exact hy.2) j
  rw [hr]
  exact (Ioc_subset_Ioc ((hx.1.trans hx.2).trans hb') le_rfl).trans ht
end Wits.Gaussian.V14.CheckedQuad
