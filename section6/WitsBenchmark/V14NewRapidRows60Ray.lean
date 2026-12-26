/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidHighCharge
public import WitsBenchmark.V14CP45Trace_M
public import WitsBenchmark.V14SavingOuterFineSum
public import WitsBenchmark.V14SavingOuterAmount

@[expose] public section

/-! Recheck the existing prefix computation in its own namespace. The proof
uses V14SavingOuterConeGate, V14SavingOuterGateTails, V14SavingOuterFineTable,
the single radius comparison from V14SavingOuterConeModes and the prefix
witnesses from V14FencePlan, V14FenceRows, V14FenceBill and V14FenceSweep.
The second computation compares the bill to a *different* cone at each
potentially failing displacement. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60RayProof
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 15000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem gate_window_sum (f : ℕ → ℝ) {m n N : ℕ} (hm : m ≤ n) (hn : n ≤ N) :
    (∑ i ∈ Finset.range N, if m ≤ i ∧ i < n then f i else 0) =
      ∑ i ∈ Finset.range (n-m), f (m+i) := by
  let g (i : ℕ) := if m ≤ i ∧ i < n then f i else 0
  have a : ∑ i ∈ Finset.range m, g i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact if_neg (fun h => not_le.mpr (Finset.mem_range.mp hi) h.1)
  have b : ∑ i ∈ Finset.range (N-n), g (n+i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun h => not_lt.mpr (Nat.le_add_right n i) h.2)
  have c : ∑ i ∈ Finset.range (n-m), g (m+i) = ∑ i ∈ Finset.range (n-m), f (m+i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact if_pos (by omega)
  change ∑ i ∈ Finset.range N, g i = _
  have d := Finset.sum_range_add g n (N-n)
  have e := Finset.sum_range_add g m (n-m)
  rw [Nat.add_sub_of_le hn,b,add_zero] at d
  rw [Nat.add_sub_of_le hm,a,zero_add,c] at e
  exact d.trans e

/-- Keep the inner observation sum, telescoping only the tails before
    index m and from index n onwards. The right tail uses four masses. -/
theorem gate_bill (p : Parameters) {A L Q v : ℝ} {m n : ℕ}
    (hQ : Q ∈ Icc (3:ℝ) 5.75) (hl : 0 ≤ L) (hm : m ≤ n) (hn : n ≤ 1650)
    (hv : 1 ≤ v-obs m) (hd : 1 ≤ obs n-0.20*Q) :
    obsTable 0.46 v (envelope p A Q L) (coverB v) ≤
      (∑ i ∈ Finset.range (n-m), 0.01*obsCap 0.46 v (envelope p A Q L (obs (m+i)))
        (coverB v (obs (m+i))) (obs (m+i))) +
      (v+0.46)^2 * (capTail (v-obs m) + firstMass p A Q L * capTail (obs n) +
        secondMass p A Q * capTail (obs n-0.30) +
        (tail p (A+1.5)/tail p (A+Q)) * capTail (obs n-0.60) +
        (tail p (A+3)/tail p (A+Q)) * capTail (obs n-0.20*Q)) +
      debit (v-1.5) + debit (18-v) := by
  let f (i : ℕ) := 0.01*obsCap 0.46 v (envelope p A Q L (obs i)) (coverB v (obs i)) (obs i)
  have hq : Q ∈ Icc (0:ℝ) 5.75 := ⟨by linarith only [hQ.1],hQ.2⟩
  have hg : 0 ≤ v := by linarith only [hv,obs_lo m]
  have hr : 0 ≤ firstMass p A Q L :=
    (div_pos (mul_pos (by norm_num) (tpos p _)) (tpos p _)).le
  have hs : 0 ≤ secondMass p A Q := (div_pos (tpos p _) (tpos p _)).le
  have ht (z : ℝ) : 0 ≤ tail p z / tail p (A+Q) := (div_pos (tpos p _) (tpos p _)).le
  have h₀ := late_sum (show 1 ≤ obs n-0 by linarith only [obs_lo n]) 1650
  rw [sub_zero] at h₀
  have h₁ := late_sum (show 1 ≤ obs n-0.30 by linarith only [hd,hQ.1]) 1650
  have h₂ := late_sum (show 1 ≤ obs n-0.60 by linarith only [hd,hQ.1]) 1650
  have h₃ := late_sum hd 1650
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (early_sum (hm.trans hn) hv)
    (mul_le_mul_of_nonneg_left h₀ hr)) (mul_le_mul_of_nonneg_left h₁ hs))
    (mul_le_mul_of_nonneg_left h₂ (ht (A+1.5)))) (mul_le_mul_of_nonneg_left h₃ (ht (A+3)))
  unfold obsTable
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  apply le_trans _ (add_le_add (gate_window_sum f hm hn).le
    (mul_le_mul_of_nonneg_left hsum (sq_nonneg (v+0.46))))
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hh := envelope_pos p A (obs i) hq hl
  have hb : 0 < coverB v (obs i) := positive_bell _
  by_cases ha : i < m
  · have ha' := ha.trans_le hm
    simp only [if_neg (show ¬(m ≤ i ∧ i < n) by omega),late,if_pos ha',early_exact ha hv,
      mul_zero,add_zero,zero_add]
    rw [mul_left_comm ((v+0.46)^2)]
    exact mul_le_mul_of_nonneg_left ((obs_reduced hh hg).trans
      (mul_le_mul_of_nonneg_left (sum_harm hh hb.le).2 (sq_nonneg _))) (by norm_num)
  by_cases hu : i < n
  · simp only [if_pos (show m ≤ i ∧ i < n by omega),f,late,if_pos hu,early,if_neg ha,
      mul_zero,add_zero,le_refl]
  have hw := (sum_harm hb hh.le).2
  rw [show harm (coverB v (obs i)) (envelope p A Q L (obs i)) =
    harm (envelope p A Q L (obs i)) (coverB v (obs i)) by unfold harm;ring] at hw
  have hx := hw.trans (four_masses p A L hQ (obs_lo i))
  have hz := mul_le_mul_of_nonneg_left ((obs_reduced hh hg).trans
    (mul_le_mul_of_nonneg_left hx (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 0.01)
  apply hz.trans
  simp only [if_neg (show ¬(m ≤ i ∧ i < n) by omega),late,if_neg hu,early,if_neg ha,sub_zero]
  exact le_of_eq (by ring)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60RayProof

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Rows60Ray
open Parameters Local Local.Low TableBound Real Trace Packet Central
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 32000000
set_option maxRecDepth 52000
set_option Elab.async false

/-- The rational charges bound all five terms outside the retained window. -/
theorem gate_tails_val {R S T U : F} {r s t u : ℝ} {d v m n : ℕ}
    (hr : r ≤ R.val) (hs : s ≤ S.val) (ht : t ≤ T.val) (hu : u ≤ U.val)
    (hv : tick m < v) (hd : d < tick n) :
    (pt v + 0.46)^2 * (capTail (pt v-obs m) + r*capTail (obs n) +
      s*capTail (obs n-0.30) + t*capTail (obs n-0.60) + u*capTail (obs n-pt d)) ≤
    (gateTails R S T U d v m n).val := by
  have hg : (g (v+460)).val = pt v + 0.46 := by
    rw [val_g,Nat.cast_add,Nat.cast_ofNat,pt]
    ring
  have hn : 1500 ≤ tick n := by unfold tick;omega
  have h₀ : 0 < tick n := by omega
  have h₁ : 0 < tick n-300 := by omega
  have h₂ : 0 < tick n-600 := by omega
  have h₃ : 0 < tick n-d := by omega
  simp only [gateTails,val_times,val_plus,hg,←sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [←tick_value m,←tick_value n,←delta_val hv.le,←delta_val hd.le,
    ←show pt 300=0.30 by norm_num [pt],←show pt 600=0.60 by norm_num [pt],
    ←delta_val (show 300 ≤ tick n by omega),←delta_val (show 600 ≤ tick n by omega)]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (tail_price (show 0 < v-tick m by omega))
    (mul_le_mul hr (tail_price h₀) (small_tail h₀) (nonneg _)))
    (mul_le_mul hs (tail_price h₁) (small_tail h₁) (nonneg _)))
    (mul_le_mul ht (tail_price h₂) (small_tail h₂) (nonneg _)))
    (mul_le_mul hu (tail_price h₃) (small_tail h₃) (nonneg _))

/-- Assemble the refined observation charge from a certificate on the
    retained cells, the four tail ratios and the two omitted tails. -/
theorem fine_table_val {p : Parameters} {l A q L v t m n : ℕ}
    (hp : p.σ=5) (hc : Guarded l A q L v) (hf : refined l A q L v t m n)
    (hint : ∀ (R S T U : F),
      firstMass p (pt A) (pt q) (pt L) ≤ R.val →
      secondMass p (pt A) (pt q) ≤ S.val →
      tail p (pt A + 1.5)/tail p (pt A+pt q) ≤ T.val →
      tail p (pt A + 3)/tail p (pt A+pt q) ≤ U.val →
      (∑ i ∈ Finset.range (n-m), 0.01*obsCap 0.46 (pt v)
        (envelope p (pt A) (pt q) (pt L) (obs (m+i))) (coverB (pt v) (obs (m+i))) (obs (m+i))) ≤
        (frac (fineSum R S T U (q/5) v m n) (100000000*denom)).val) :
    obsTable 0.46 (pt v) (envelope p (pt A) (pt q) (pt L)) (coverB (pt v)) ≤
      (fineTable A q L v m n).val := by
  have hq5 := grid_of_guarded hc
  obtain ⟨⟨he,hf'⟩,_,⟨hvu,_,_,hqu,hl,_,ha,_⟩⟩ := hc
  obtain ⟨⟨ht,hu⟩,⟨hql,hvl,hm,hn,hd,hv⟩,_⟩ := hf
  have hR : firstMass p (pt A) (pt q) (pt L) ≤ (g 1001*ratio (A-L) (A+q)).val := by
    have hh := ratio_bound hp (show 0<A-L by omega) (show A-L ≤ A+q by omega) he
    rw [delta_val hl.le,sum_val] at hh
    rw [firstMass,mul_div_assoc,val_times,show (g 1001).val = 1.001 by rw [val_g];norm_num]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  have hS : secondMass p (pt A) (pt q) ≤ (ratio A (A+q)).val := by
    have hh := ratio_bound hp ha (show A ≤ A+q by omega) hf'
    rw [sum_val] at hh
    exact hh
  have hT := ratio_bound hp (show 0<A+1500 by omega) (show A+1500 ≤ A+q by omega) ht
  have hU := ratio_bound hp (show 0<A+3000 by omega) (show A+3000 ≤ A+q by omega) hu
  rw [sum_val,sum_val,show pt 1500=1.5 by norm_num [pt]] at hT
  rw [sum_val,sum_val,show pt 3000=3 by norm_num [pt]] at hU
  have hmid := hint _ _ _ _ hR hS hT hU
  have htails := gate_tails_val hR hS hT hU (show tick m < v by omega)
    (show q/5 < tick n by omega)
  rw [hq5] at htails
  have hQ : pt q ∈ Icc (3:ℝ) 5.75 := by
    have hx : (q:ℝ) ≤ 5750 := by exact_mod_cast hqu
    have hy : (3000:ℝ) ≤ q := by exact_mod_cast hql
    unfold pt
    constructor <;> linarith only [hx,hy]
  have hev : 1 ≤ pt v - obs m := by
    have hx : (1000:ℝ)+(tick m:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
    rw [←tick_value]
    unfold pt
    linarith only [hx]
  have hed : 1 ≤ obs n - 0.20*pt q := by
    have hx : (1000:ℝ)+((q/5:ℕ):ℝ) ≤ (tick n:ℝ) := by exact_mod_cast hd
    rw [←hq5,←tick_value]
    unfold pt
    linarith only [hx]
  apply (Rows60RayProof.gate_bill p hQ (show 0 ≤ pt L by unfold pt;positivity) hm hn hev hed).trans
  have hleft := side_price (show 0<v-1500 by omega)
  have hright := side_price (show 0<18000-v by omega)
  rw [delta_val (show 1500 ≤ v by omega),show pt 1500=1.5 by norm_num [pt]] at hleft
  rw [delta_val hvu.le,show pt 18000=18 by norm_num [pt]] at hright
  simp only [fineTable,val_plus]
  exact add_le_add (add_le_add (add_le_add hmid htails) hleft) hright

open Saving.Near
variable {c : ℝ}

/-- The refined numerical test uses the conservative radius 0.46,
    which dominates both shorter-interval radii. -/
theorem radius_bound (p : Parameters) (l A e Q L ξ : ℝ)
    (hc : c ∈ Icc (0:ℝ) 0.46) (hv : 0 ≤ b0 A Q ξ) (hl : 0 ≤ L)
    (hQ : Q ∈ Icc (0:ℝ) 5.75) :
    bill p l A e Q L ξ c ≤ bill p l A e Q L ξ 0.46 := by
  simp only [bill,obsTable]
  refine add_le_add le_rfl (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by norm_num)
  unfold obsCap
  split
  · exact le_rfl
  have hh := envelope_pos p A (obs i) hQ hl
  have hb : 0 < coverB (b0 A Q ξ) (obs i) := positive_bell _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg hv hc.1)
    (add_le_add le_rfl hc.2) _) (sum_harm hh hb.le).1

variable {p : Parameters} {l A Q L v t m n s j x : ℕ} {ξ : ℝ}

/-- The prefix comparison uses the lower signal endpoint in the cone.
The observation table still uses both endpoints of the signal cell. -/
theorem strong_bill (hp : p.σ=5) (hc : Strong l A Q L v t m n)
    (hv : b0 (pt A) (pt Q) ξ=pt v) (hr : c ∈ Icc (0:ℝ) 0.46) :
    bill p (pt l) (pt A) (pt Q-0.025) (pt Q) (pt L) ξ c <
      0.04*leftEffort p (pt l+(pt Q-0.025)) (pt t) := by
  obtain ⟨hg,hf,hs⟩ := hc
  have ht := fine_table_val hp hg hf (fine_sum_val hg hf)
  obtain ⟨_,_,⟨_,h₀,h₁,h₂,_,hl,ha,_⟩⟩ := hg
  have hv' : 0 ≤ b0 (pt A) (pt Q) ξ := by rw [hv];unfold pt;positivity
  have hq : pt Q ∈ Icc (0:ℝ) 5.75 := by
    have : (Q:ℝ) ≤ 5750 := by exact_mod_cast h₂
    unfold pt
    exact ⟨by positivity,by linarith only [this]⟩
  refine lt_of_le_of_lt (radius_bound _ _ _ _ _ _ _ hr hv' (by unfold pt;positivity) hq) ?_
  simp only [bill,hv]
  have he : pt l+(pt Q-0.025)=pt (l+Q-25) := by
    rw [delta_val (by omega),sum_val,show pt 25=0.025 by norm_num [pt]]
    ring
  rw [he]
  apply join_costs hs _ _ _ ht
  · apply charge_upper hp (by omega) (by omega)
    rw [delta_val (by omega),delta_val (by omega),sum_val,sum_val]
    ring
  · rw [←sum_val]
    apply left_upper hp (by omega) (by omega)
    · rw [sum_val,sum_val,sum_val,show pt 25=0.025 by norm_num [pt]]
      ring
    have hh : (Q:ℝ) ≤ v := by exact_mod_cast h₀
    unfold pt;linarith only [hh]
  apply left_lower hp (by omega) (by omega)
  rw [sum_val (l+Q-25)]

theorem signal_eq (s x : ℕ) (hx : x ≤ 250) :
    b0 (pt (start s+250)) (pt (q s)) (pt x)=pt (signal s x) := by
  unfold b0 pt start q signal
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem q_eq (s : ℕ) : pt (q s) = node (stop s) + 0.025 := by
  unfold pt q node
  push_cast
  ring

theorem price (hp : p.σ=5) {win : ℕ × ℕ} (ht : Test s L x win)
    (hx : x ≤ 250) (hr : c ∈ Icc (0:ℝ) 0.46) :
    bill p (centerLo s) (centerHi s) (node (stop s)) (node (stop s)+0.025) (pt L) (pt x) c <
      0.04*leftEffort p (centerLo s+node (stop s)) (pt (row s).cone) := by
  have h := strong_bill hp ht (signal_eq s x hx) hr
  rw [pt_high,pt_start,q_eq,add_sub_cancel_right] at h
  exact h

theorem band_price (hp : p.σ=5) (hg : Good s) {a b β : ℝ}
    (hc : RowCode s a b β ξ c) :
    bill p (centerLo s) (centerHi s) (node (stop s)) (node (stop s)+0.025) b ξ c <
      0.04*leftEffort p (centerLo s+node (stop s)) (pt (row s).cone) := by
  obtain ⟨_,_,_,h,h'⟩ := hg
  have he := price hp h (by decide) (by norm_num : (0.46:ℝ) ∈ Icc (0:ℝ) 0.46)
  rw [pt_length,pt_high,show pt 0=0 by norm_num [pt]] at he
  cases hc with
  | short hs =>
    have hh := price hp (h' hs).1 (by decide) (by norm_num : (0.26:ℝ) ∈ Icc (0:ℝ) 0.46)
    rw [show pt 2700=2.7 by norm_num [pt],show pt 250=0.25 by norm_num [pt]] at hh
    exact hh
  | medium hs =>
    have hh := price hp (h' hs).2 (by decide) (by norm_num : (0.35:ℝ) ∈ Icc (0:ℝ) 0.46)
    rw [show pt 3650=3.65 by norm_num [pt],show pt 150=0.15 by norm_num [pt]] at hh
    exact hh
  | long _ | middle _ _ | late _ => exact he

theorem stop_cell (hp : p.σ=5) (hg : Good s) {a b β : ℝ}
    (hc : RowCode s a b β ξ c) (hj : stop s ≤ j) :
    ¬ PrefixOK p s j b ξ c := by
  intro h
  have ht := h (stop s) hg.1 hj
  rw [←cone_cost_mean hp] at ht
  have hh : 0.04*(pt (row s).cone)^2 ≤ 0.032*(node (stop s))^2 := by
    have h₁ := Nat.cast_le (α:=ℝ) |>.mpr hg.2.2.1
    push_cast at h₁
    unfold pt node
    linarith only [h₁]
  exact not_lt.mpr ((floor_cost hp le_rfl (by unfold pt;positivity) hh).trans ht)
    (band_price hp hg hc)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Rows60Ray
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Rows60Ray
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near Late
set_option maxHeartbeats 24000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s j t : ℕ} {m L β ξ c y : ℝ}

theorem full_bill (hp : p.σ=5) (hs : 40 ≤ s) (hc : RowCode s m L β ξ c)
    (ht : Check s t j) (hy : 0.04*(pt t)^2 ≤ y) :
    bill p (centerLo s) (centerHi s) (node j) (node j+0.025) L ξ c <
      coneMean p (centerLo s+node j) y := by
  have hv : b0 (pt (start s+250)) (pt (trialQ j)) 0=pt (trialV s j 0) := by
    unfold b0 pt start trialQ trialV
    rw [Nat.sub_zero]
    push_cast
    ring
  have hq : pt (trialQ j) = node j + 0.025 := by
    unfold pt trialQ node
    push_cast
    ring
  have h := strong_bill hp ht hv (by norm_num : (0.46:ℝ) ∈ Icc (0:ℝ) 0.46)
  rw [pt_length,pt_high,pt_start,hq,add_sub_cancel_right] at h
  have hx := h.trans_le (floor_cost hp le_rfl (by unfold pt; positivity) hy)
  cases hc <;> first | omega | exact hx

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Rows60Ray
