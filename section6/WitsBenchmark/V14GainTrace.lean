/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingRateProof
public import WitsBenchmark.V14SavingMeasureUpper

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 5600000
set_option maxRecDepth 24000
set_option Elab.async false
variable {g u x y w t b l V : ℝ} {i : ℕ}

/-- A certificate for a range of gap sizes and risk indices. -/
structure Quote where
  m : ℕ
  k : ℕ
  j : ℕ
  l : ℕ
  p : ℕ
  cut : ℕ
  idx : Fin 445
  tr : Fin 109
  w : ℕ

def fixed (q : Quote) (_ : ℕ) := (zCount q.tr,q.w)
def Good (q : Quote) : Prop :=
  0 < q.m ∧ 0 < q.w ∧ (q.w:ℤ) = actual68 q.idx ∧
  0 < q.j ∧ q.j ≤ 40 ∧ 0 < q.l ∧ q.l ≤ Saving.Hard.Price.scale ∧ Saving.Hard.Price.scale < 16*q.l ∧
  hiE (137000*q.j)*Saving.Hard.Price.scale < q.l*Acc.Q ∧
  zCount q.tr ≤ q.cut ∧ 2000 ≤ q.m*(q.cut-zCount q.tr) ∧ q.cut ≤ 2000 ∧
  trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q)
instance (q : Quote) : Decidable (Good q) := by unfold Good Priced;infer_instance

variable {q : Quote}
theorem allowed (h : Good q) :
    0.025 ≤ (q.j:ℝ)/40 ∧ (q.j:ℝ)/40 ≤ 1 ∧
    1/16 < asDyadic q.l ∧ Real.exp (-2.74*((q.j:ℝ)/40)) < asDyadic q.l ∧
    asDyadic q.l ≤ 1 := by
  obtain ⟨_,_,_,hj,hu,_,hs,hb,he,_⟩ := h
  have h₁ : (1:ℝ) ≤ q.j := by exact_mod_cast hj
  have h₂ : (q.j:ℝ) ≤ 40 := by exact_mod_cast hu
  have h₄ : (Saving.Hard.Price.scale:ℝ) < 16*q.l := by exact_mod_cast hb
  have h₅ : (q.l:ℝ) ≤ Saving.Hard.Price.scale := by exact_mod_cast hs
  have hn : 0 < (Saving.Hard.Price.scale:ℝ) := by norm_num [Saving.Hard.Price.scale]
  rw [read_scale]
  refine ⟨by linarith only [h₁],by linarith only [h₂],
    (lt_div_iff₀ hn).mpr (by linarith only [h₄]),?_,
    (div_le_iff₀ hn).mpr (by linarith only [h₅])⟩
  rw [show -2.74*((q.j:ℝ)/40) = -((137000*q.j:ℕ):ℝ)/2000000 by push_cast;ring]
  refine (exp_bounds _).2.trans_lt ?_
  exact (div_lt_div_iff₀ qpos hn).mpr (by exact_mod_cast he)

theorem larger_trace (hu : 0 < u) (hg : u ≤ g) (hw : 0 < w) (z : Fin 109) :
    traceSum u w z ≤ traceSum g w z := by
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hh : zGrid (i+1) ≤ zTrial z := by
    unfold zTrial zGrid
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi') (by norm_num))
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hg (sub_nonpos.mpr hh))
  have hp : Trace.trial u w (zTrial z) (zGrid (i+1)) ≤ Trace.trial g w (zTrial z) (zGrid (i+1)) := by
    unfold Trace.trial
    exact div_le_div₀ (mul_nonneg (hu.le.trans hg) hw.le) (mul_le_mul_of_nonneg_right hg hw.le)
      (by positivity) (add_le_add le_rfl he)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (phi_pos _ _).le
  exact pow_le_pow_left₀ (le_max_right _ _)
    (barrier_mono (neg_pos.mpr (z_subcell z hi').2.1) hp) _

/-- On the decreasing branch the upper trace amplitude also transfers
from the smaller gap. -/
theorem decay (hu : 0 < u) (hg : u ≤ g) (hw : 0 ≤ w) (hx : 1 ≤ u*x) :
    g*w*Real.exp (-g*x) ≤ u*w*Real.exp (-u*x) := by
  have h : g ≤ u*Real.exp ((g-u)*x) := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((g-u)*x)) hu.le
    linarith only [he,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hg)]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hw)
    (Real.exp_pos _).le)
  rw [mul_right_comm u,mul_assoc,←Real.exp_add,show (g-u)*x + -g*x = -u*x by ring]

theorem weaker (hu : 0 < u) (hg : u ≤ g) (hw : 0 ≤ w) :
    linearBill w g l b t ≤ linearBill w u l b t := by
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) hu hg)) hw) le_rfl

def Paid (q : Quote) (g V : ℝ) :=
  ∃ H W : ℕ → ℝ,
    (∀ i < 2000, ∀ z ∈ Ioc (Saving.node i) (Saving.node (i+1)), φ 0 z ≤ H i) ∧
    (∀ i < 2000, WCell g V (asDyadic q.l) ((q.j:ℝ)/40) i (W i)) ∧
    upperMass H W+1/10^6*((q.j:ℝ)/40) ≤ asDyadic q.p

theorem paid (h : Good q) (hg : (q.m:ℝ)/10 ≤ g) (hv : V ≤ ((q.k:ℝ)+1)/100) :
    Paid q g V := by
  obtain ⟨hm,hw,he,_,hj,hl,_,_,_,hh,hd,hc,ht,hp⟩ := h
  refine ⟨fun i => readQ (bellNode i),
    fun i => readQ (Acc.rate q.m q.l q.j q.cut (fixed q) i),
    fun i _ _ hz => node_major i hz,?_,mass_pay hp⟩
  intro i hi
  change WCell _ _ _ _ _ (readQ (Acc.rate q.m q.l q.j q.cut (fixed q) i))
  rcases lt_or_ge i q.cut with hs|hs
  · left
    let b := min (ratioHi q.j i) (ratioHi q.j (q.cut-1))
    have h₀ : b*Saving.Hard.Price.scale < q.l*Acc.Q :=
      (Nat.mul_le_mul_right _ (min_le_right _ _)).trans_lt hp.1
    have hb : ratio ((q.j:ℝ)/40) (Saving.node (i+1)) ≤ readQ b := by
      unfold b readQ
      rw [Nat.cast_min,←min_div_div_right qpos.le]
      refine le_min (Acc.ratio_bound q.j i hj hi) ?_
      apply le_trans _ (Acc.ratio_bound q.j (q.cut-1) hj (by omega))
      apply ratio_mono (by positivity)
      unfold Saving.node
      exact add_le_add_right (div_le_div_of_nonneg_right (by exact_mod_cast
        (show i+1 ≤ q.cut-1+1 by omega)) (by norm_num)) _
    have hq := fee_quad _ _ q.j h₀
    rw [Acc.rate,if_pos hs]
    exact ⟨hb.trans_lt hq.1,(quadratic_mono (Real.exp_pos _) hb hq.1 _).trans hq.2⟩
  have hu : 0 < (q.m:ℝ)/10 := by positivity
  have hq : 0 < (q.w:ℝ)/two68 := by unfold two68;positivity
  have hv' := (hv.trans_lt (seed hw q.tr ht)).trans_le (larger_trace hu hg hq q.tr)
  have hz : zTrial q.tr ≤ Saving.node i := by
    unfold zTrial Saving.node zGrid
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hh.trans hs)) (by norm_num))
  have hx : 1 ≤ (q.m:ℝ)/10 * (Saving.node i-zTrial q.tr) := by
    have hd' := Nat.cast_le (α:=ℝ) |>.mpr (hd.trans (Nat.mul_le_mul_left q.m
      (Nat.sub_le_sub_right hs (zCount q.tr))))
    rw [Nat.cast_ofNat,Nat.cast_mul,Nat.cast_sub (hh.trans hs)] at hd'
    unfold Saving.node zTrial zGrid
    linarith only [hd']
  have he' : weightAt q.idx = (q.w:ℝ)/two68 := by
    rw [weightAt,←he,Int.cast_natCast]
    norm_num [two68]
  right
  refine ⟨q.idx,q.tr,by rw [he'];exact hv',hz,?_⟩
  have hy := (decay hu hg hq.le hx).trans (lift_high _ _ i _ (hh.trans hs))
  have hr := Acc.ratio_bound q.j i hj hi
  have hb : 0 < ratioHi q.j i := by
    apply Nat.pos_of_ne_zero
    intro hhbad
    rw [hhbad,readQ,Nat.cast_zero,zero_div] at hr
    exact not_le.mpr (Real.exp_pos _) hr
  rw [he',Acc.rate,if_neg (not_lt.mpr hs)]
  have hg' := hu.trans_le hg
  refine (weaker hu hg (by positivity)).trans ?_
  exact (linear_mono (by positivity) hy (Real.exp_pos _) hr hu (by positivity) _).trans
    (fee_linear _ _ _ _ _ hm hl hb)

end Wits.Gaussian.V14.Geo.OuterTrial.Gain
