/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRayPlan
public import WitsBenchmark.V14CP94Depot004
public import WitsBenchmark.V14SavingOuterFineSum
public import WitsBenchmark.V14SavingOuterAmount
public import WitsBenchmark.V14NewRapidRayP000_M
public import WitsBenchmark.V14GainAverage
public import WitsBenchmark.V14GainTrace

@[expose] public section

/- V14NewRapidRayMethods -/
section

/-! Recheck the existing prefix computation in its own namespace. The proof
uses V14SavingOuterConeGate, V14SavingOuterGateTails, V14SavingOuterFineTable,
the single radius comparison from V14SavingOuterConeModes and the prefix
witnesses from V14FencePlan, V14FenceRows, V14FenceBill and V14FenceSweep.
The second computation compares the bill to a *different* cone at each
potentially failing displacement. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.RayProof
open Parameters Local Local.Low TableBound Real Trace Packet Central
set_option maxHeartbeats 15000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem p94_29_gate_window_sum (f : ℕ → ℝ) {m n N : ℕ} (hm : m ≤ n) (hn : n ≤ N) :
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
  apply le_trans _ (add_le_add (p94_29_gate_window_sum f hm hn).le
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

end Wits.Gaussian.V14.Geo.OuterTrial.RayProof

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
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
  apply (RayProof.gate_bill p hQ (show 0 ≤ pt L by unfold pt;positivity) hm hn hev hed).trans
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

variable {i k : ℕ} {next : Bool} {a b β y w : ℝ}

theorem verify_price (hp : p.σ=5) {win : ℕ × ℕ} (ht : Verify s j L x win)
    (hx : x ≤ 250) (hr : c ∈ Icc (0:ℝ) 0.46) :
    bill p (centerLo s) (centerHi s) (node j) (node j+0.025) (pt L) (pt x) c <
      0.04*leftEffort p (centerLo s+node j) (pt (25*step s)) := by
  have hv : b0 (pt (start s+250)) (pt (trialQ j)) (pt x)=pt (trialV s j x) := by
    unfold b0 pt start trialQ trialV
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hq : pt (trialQ j) = node j + 0.025 := by
    unfold pt trialQ node
    push_cast
    ring
  have h := strong_bill hp ht hv hr
  rw [pt_high,pt_start,hq,add_sub_cancel_right] at h
  exact h

theorem group_price (hp : p.σ=5) (hg : Verified s j) (hc : RowCode s a b β ξ c) :
    bill p (centerLo s) (centerHi s) (node j) (node j+0.025) b ξ c <
      0.04*leftEffort p (centerLo s+node j) (pt (25*step s)) := by
  obtain ⟨h,h'⟩ := hg
  have he := verify_price hp h (by decide) (by norm_num : (0.46:ℝ) ∈ Icc (0:ℝ) 0.46)
  rw [pt_length,pt_high,show pt 0=0 by norm_num [pt]] at he
  cases hc with
  | short hs =>
    have hh := verify_price hp (h' hs).1 (by decide) (by norm_num : (0.26:ℝ) ∈ Icc (0:ℝ) 0.46)
    rw [show pt 2700=2.7 by norm_num [pt],show pt 250=0.25 by norm_num [pt]] at hh
    exact hh
  | medium hs =>
    have hh := verify_price hp (h' hs).2 (by decide) (by norm_num : (0.35:ℝ) ∈ Icc (0:ℝ) 0.46)
    rw [show pt 3650=3.65 by norm_num [pt],show pt 150=0.15 by norm_num [pt]] at hh
    exact hh
  | long _ | middle _ _ | late _ => exact he

open FineGate
open GateCount

private theorem p94_29_j_from_cap {d u r : ℕ}
    (hn : Necessary p next s i j k a b β ξ c y w) (hd : j+d ≤ i)
    (hr : riskUnits s j ≤ r) (he : r + u*u ≤ d*d) : u ≤ j := by
  by_contra! hj
  have hcap := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₀ : d ≤ GateCount.base i j := by unfold GateCount.base;omega
  have h₁ := Nat.mul_le_mul h₀ h₀
  have h₂ : j+1 ≤ u := by omega
  have h₃ := Nat.mul_le_mul h₂ h₂
  omega

theorem range_of_length (hn : Necessary p next s i j k a b β ξ c y w)
    (hbad : 27*j + lengthMilli s i ≤ 27*(i+1)) :
    minimum s ≤ j ∧ j+step s ≤ i := by
  have hr := risk_max s j
  have h₁ : j+177 ≤ i := by unfold lengthMilli at hbad;split_ifs at hbad <;> omega
  have h₂ : 150 ≤ j := p94_29_j_from_cap hn h₁ hr (by decide)
  by_cases hs : s < 8
  · refine ⟨?_,by rw [step,if_pos hs];exact h₁⟩
    by_cases hf : s < 5
    · rw [minimum,if_pos hf]
      exact p94_29_j_from_cap hn h₁ (show riskUnits s j ≤ 6400 by
        unfold riskUnits;rw [if_pos hf];exact min_le_left _ _) (by decide)
    rw [minimum,if_neg hf]
    by_cases hg : s < 7
    · rw [if_pos hg]
      exact p94_29_j_from_cap hn h₁ (show riskUnits s j ≤ 6800 by
        unfold riskUnits;rw [if_neg hf,if_pos hg];exact min_le_left _ _) (by decide)
    rw [if_neg hg,if_pos hs]
    exact h₂
  have h₃ : j+188 ≤ i := by unfold lengthMilli at hbad;split_ifs at hbad <;> omega
  have h₄ : 162 ≤ j := p94_29_j_from_cap hn h₃ hr (by decide)
  by_cases ht : s < 30
  · unfold minimum step
    split_ifs <;> omega
  have h₅ : j+209 ≤ i := by unfold lengthMilli at hbad;split_ifs at hbad <;> omega
  have h₆ : 186 ≤ j := p94_29_j_from_cap hn h₅ hr (by decide)
  by_cases hu : s < 57
  · unfold minimum step
    split_ifs <;> omega
  have h₇ : j+225 ≤ i := by unfold lengthMilli at hbad;split_ifs at hbad <;> omega
  have h₈ : 204 ≤ j := p94_29_j_from_cap hn h₇ hr (by decide)
  unfold minimum step
  split_ifs <;> omega


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end
end

/- V14NewRapidRayP080 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem good80 : Good 80 := by decide +kernel
theorem good81 : Good 81 := by decide +kernel
theorem good82 : Good 82 := by decide +kernel
theorem good83 : Good 83 := by decide +kernel
theorem good84 : Good 84 := by decide +kernel
theorem good85 : Good 85 := by decide +kernel
theorem good86 : Good 86 := by decide +kernel
theorem good87 : Good 87 := by decide +kernel
theorem good88 : Good 88 := by decide +kernel
theorem good89 : Good 89 := by decide +kernel
theorem good90 : Good 90 := by decide +kernel
theorem good91 : Good 91 := by decide +kernel
theorem good92 : Good 92 := by decide +kernel
theorem good93 : Good 93 := by decide +kernel
theorem good94 : Good 94 := by decide +kernel
theorem good95 : Good 95 := by decide +kernel
theorem good96 : Good 96 := by decide +kernel
theorem good97 : Good 97 := by decide +kernel
theorem good98 : Good 98 := by decide +kernel
theorem good99 : Good 99 := by decide +kernel
theorem good100 : Good 100 := by decide +kernel
theorem good101 : Good 101 := by decide +kernel
theorem good102 : Good 102 := by decide +kernel
theorem good103 : Good 103 := by decide +kernel
theorem good104 : Good 104 := by decide +kernel
theorem good105 : Good 105 := by decide +kernel
theorem good106 : Good 106 := by decide +kernel
theorem good107 : Good 107 := by decide +kernel
theorem good108 : Good 108 := by decide +kernel
theorem good109 : Good 109 := by decide +kernel
theorem good110 : Good 110 := by decide +kernel
theorem good111 : Good 111 := by decide +kernel
theorem good112 : Good 112 := by decide +kernel
theorem good113 : Good 113 := by decide +kernel
theorem good114 : Good 114 := by decide +kernel
theorem good115 : Good 115 := by decide +kernel
theorem good116 : Good 116 := by decide +kernel
theorem good117 : Good 117 := by decide +kernel
theorem good118 : Good 118 := by decide +kernel
theorem good119 : Good 119 := by decide +kernel
theorem good120 : Good 120 := by decide +kernel
theorem good121 : Good 121 := by decide +kernel
theorem good122 : Good 122 := by decide +kernel
theorem good123 : Good 123 := by decide +kernel

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayPrefix -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem goodFrom0_0 : Range Good 0 10 := by
  intro s ha hb
  by_cases h0 : s=0
  · subst s;exact good0
  by_cases h1 : s=1
  · subst s;exact good1
  by_cases h2 : s=2
  · subst s;exact good2
  by_cases h3 : s=3
  · subst s;exact good3
  by_cases h4 : s=4
  · subst s;exact good4
  by_cases h5 : s=5
  · subst s;exact good5
  by_cases h6 : s=6
  · subst s;exact good6
  by_cases h7 : s=7
  · subst s;exact good7
  by_cases h8 : s=8
  · subst s;exact good8
  have he : s=9 := by omega
  subst s;exact good9

theorem goodFrom0_10 : Range Good 10 20 := by
  intro s ha hb
  by_cases h10 : s=10
  · subst s;exact good10
  by_cases h11 : s=11
  · subst s;exact good11
  by_cases h12 : s=12
  · subst s;exact good12
  by_cases h13 : s=13
  · subst s;exact good13
  by_cases h14 : s=14
  · subst s;exact good14
  by_cases h15 : s=15
  · subst s;exact good15
  by_cases h16 : s=16
  · subst s;exact good16
  by_cases h17 : s=17
  · subst s;exact good17
  by_cases h18 : s=18
  · subst s;exact good18
  have he : s=19 := by omega
  subst s;exact good19

theorem goodFrom0_20 : Range Good 20 30 := by
  intro s ha hb
  by_cases h20 : s=20
  · subst s;exact good20
  by_cases h21 : s=21
  · subst s;exact good21
  by_cases h22 : s=22
  · subst s;exact good22
  by_cases h23 : s=23
  · subst s;exact good23
  by_cases h24 : s=24
  · subst s;exact good24
  by_cases h25 : s=25
  · subst s;exact good25
  by_cases h26 : s=26
  · subst s;exact good26
  by_cases h27 : s=27
  · subst s;exact good27
  by_cases h28 : s=28
  · subst s;exact good28
  have he : s=29 := by omega
  subst s;exact good29

theorem goodFrom0_30 : Range Good 30 40 := by
  intro s ha hb
  by_cases h30 : s=30
  · subst s;exact good30
  by_cases h31 : s=31
  · subst s;exact good31
  by_cases h32 : s=32
  · subst s;exact good32
  by_cases h33 : s=33
  · subst s;exact good33
  by_cases h34 : s=34
  · subst s;exact good34
  by_cases h35 : s=35
  · subst s;exact good35
  by_cases h36 : s=36
  · subst s;exact good36
  by_cases h37 : s=37
  · subst s;exact good37
  by_cases h38 : s=38
  · subst s;exact good38
  have he : s=39 := by omega
  subst s;exact good39

theorem goodFrom0_40 : Range Good 40 50 := by
  intro s ha hb
  by_cases h40 : s=40
  · subst s;exact good40
  by_cases h41 : s=41
  · subst s;exact good41
  by_cases h42 : s=42
  · subst s;exact good42
  by_cases h43 : s=43
  · subst s;exact good43
  by_cases h44 : s=44
  · subst s;exact good44
  by_cases h45 : s=45
  · subst s;exact good45
  by_cases h46 : s=46
  · subst s;exact good46
  by_cases h47 : s=47
  · subst s;exact good47
  by_cases h48 : s=48
  · subst s;exact good48
  have he : s=49 := by omega
  subst s;exact good49

theorem goodFrom0_50 : Range Good 50 60 := by
  intro s ha hb
  by_cases h50 : s=50
  · subst s;exact good50
  by_cases h51 : s=51
  · subst s;exact good51
  by_cases h52 : s=52
  · subst s;exact good52
  by_cases h53 : s=53
  · subst s;exact good53
  by_cases h54 : s=54
  · subst s;exact good54
  by_cases h55 : s=55
  · subst s;exact good55
  by_cases h56 : s=56
  · subst s;exact good56
  by_cases h57 : s=57
  · subst s;exact good57
  by_cases h58 : s=58
  · subst s;exact good58
  have he : s=59 := by omega
  subst s;exact good59

theorem goodFrom0_60 : Range Good 60 70 := by
  intro s ha hb
  by_cases h60 : s=60
  · subst s;exact good60
  by_cases h61 : s=61
  · subst s;exact good61
  by_cases h62 : s=62
  · subst s;exact good62
  by_cases h63 : s=63
  · subst s;exact good63
  by_cases h64 : s=64
  · subst s;exact good64
  by_cases h65 : s=65
  · subst s;exact good65
  by_cases h66 : s=66
  · subst s;exact good66
  by_cases h67 : s=67
  · subst s;exact good67
  by_cases h68 : s=68
  · subst s;exact good68
  have he : s=69 := by omega
  subst s;exact good69

theorem goodFrom0_70 : Range Good 70 80 := by
  intro s ha hb
  by_cases h70 : s=70
  · subst s;exact good70
  by_cases h71 : s=71
  · subst s;exact good71
  by_cases h72 : s=72
  · subst s;exact good72
  by_cases h73 : s=73
  · subst s;exact good73
  by_cases h74 : s=74
  · subst s;exact good74
  by_cases h75 : s=75
  · subst s;exact good75
  by_cases h76 : s=76
  · subst s;exact good76
  by_cases h77 : s=77
  · subst s;exact good77
  by_cases h78 : s=78
  · subst s;exact good78
  have he : s=79 := by omega
  subst s;exact good79

theorem goodFrom0_80 : Range Good 80 90 := by
  intro s ha hb
  by_cases h80 : s=80
  · subst s;exact good80
  by_cases h81 : s=81
  · subst s;exact good81
  by_cases h82 : s=82
  · subst s;exact good82
  by_cases h83 : s=83
  · subst s;exact good83
  by_cases h84 : s=84
  · subst s;exact good84
  by_cases h85 : s=85
  · subst s;exact good85
  by_cases h86 : s=86
  · subst s;exact good86
  by_cases h87 : s=87
  · subst s;exact good87
  by_cases h88 : s=88
  · subst s;exact good88
  have he : s=89 := by omega
  subst s;exact good89

theorem goodFrom0_90 : Range Good 90 100 := by
  intro s ha hb
  by_cases h90 : s=90
  · subst s;exact good90
  by_cases h91 : s=91
  · subst s;exact good91
  by_cases h92 : s=92
  · subst s;exact good92
  by_cases h93 : s=93
  · subst s;exact good93
  by_cases h94 : s=94
  · subst s;exact good94
  by_cases h95 : s=95
  · subst s;exact good95
  by_cases h96 : s=96
  · subst s;exact good96
  by_cases h97 : s=97
  · subst s;exact good97
  by_cases h98 : s=98
  · subst s;exact good98
  have he : s=99 := by omega
  subst s;exact good99

theorem goodFrom0_100 : Range Good 100 110 := by
  intro s ha hb
  by_cases h100 : s=100
  · subst s;exact good100
  by_cases h101 : s=101
  · subst s;exact good101
  by_cases h102 : s=102
  · subst s;exact good102
  by_cases h103 : s=103
  · subst s;exact good103
  by_cases h104 : s=104
  · subst s;exact good104
  by_cases h105 : s=105
  · subst s;exact good105
  by_cases h106 : s=106
  · subst s;exact good106
  by_cases h107 : s=107
  · subst s;exact good107
  by_cases h108 : s=108
  · subst s;exact good108
  have he : s=109 := by omega
  subst s;exact good109

theorem goodFrom0_110 : Range Good 110 120 := by
  intro s ha hb
  by_cases h110 : s=110
  · subst s;exact good110
  by_cases h111 : s=111
  · subst s;exact good111
  by_cases h112 : s=112
  · subst s;exact good112
  by_cases h113 : s=113
  · subst s;exact good113
  by_cases h114 : s=114
  · subst s;exact good114
  by_cases h115 : s=115
  · subst s;exact good115
  by_cases h116 : s=116
  · subst s;exact good116
  by_cases h117 : s=117
  · subst s;exact good117
  by_cases h118 : s=118
  · subst s;exact good118
  have he : s=119 := by omega
  subst s;exact good119

theorem goodFrom0_120 : Range Good 120 124 := by
  intro s ha hb
  by_cases h120 : s=120
  · subst s;exact good120
  by_cases h121 : s=121
  · subst s;exact good121
  by_cases h122 : s=122
  · subst s;exact good122
  have he : s=123 := by omega
  subst s;exact good123

theorem goodFrom0 : Range Good 0 124 :=
  (appendRange (appendRange (appendRange goodFrom0_0 (appendRange goodFrom0_10 goodFrom0_20)) (appendRange goodFrom0_30 (appendRange goodFrom0_40 goodFrom0_50))) (appendRange (appendRange goodFrom0_60 (appendRange goodFrom0_70 goodFrom0_80)) (appendRange (appendRange goodFrom0_90 goodFrom0_100) (appendRange goodFrom0_110 goodFrom0_120))))

theorem all_good {s : Nat} (hs : s < 124) : Good s :=
  goodFrom0 s (Nat.zero_le _) hs

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD030 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem full30 : Full 30 := by decide +kernel
theorem full31 : Full 31 := by decide +kernel
theorem full32 : Full 32 := by decide +kernel
theorem full33 : Full 33 := by decide +kernel
theorem full34 : Full 34 := by decide +kernel
theorem full35 : Full 35 := by decide +kernel
theorem full36 : Full 36 := by decide +kernel
theorem full37 : Full 37 := by decide +kernel
theorem full38 : Full 38 := by decide +kernel
theorem full39 : Full 39 := by decide +kernel
theorem full40 : Full 40 := by decide +kernel
theorem full41 : Full 41 := by decide +kernel
theorem full42 : Full 42 := by decide +kernel
theorem full43 : Full 43 := by decide +kernel
theorem full44 : Full 44 := by decide +kernel
theorem full45 : Full 45 := by decide +kernel
theorem full46 : Full 46 := by decide +kernel
theorem full47 : Full 47 := by decide +kernel
theorem full48 : Full 48 := by decide +kernel
theorem full49 : Full 49 := by decide +kernel
private theorem p94_32_cost50_186 : Range (Verified 50) 186 187 :=
  fromFin (by decide +kernel)
theorem full50 : Full 50 := fromRange p94_32_cost50_186 (by decide) (by decide)

private theorem p94_32_cost51_186 : Range (Verified 51) 186 187 :=
  fromFin (by decide +kernel)
theorem full51 : Full 51 := fromRange p94_32_cost51_186 (by decide) (by decide)

private theorem p94_32_cost52_186 : Range (Verified 52) 186 187 :=
  fromFin (by decide +kernel)
theorem full52 : Full 52 := fromRange p94_32_cost52_186 (by decide) (by decide)

private theorem p94_32_cost53_186 : Range (Verified 53) 186 188 :=
  fromFin (by decide +kernel)
theorem full53 : Full 53 := fromRange p94_32_cost53_186 (by decide) (by decide)

private theorem p94_32_cost54_186 : Range (Verified 54) 186 188 :=
  fromFin (by decide +kernel)
theorem full54 : Full 54 := fromRange p94_32_cost54_186 (by decide) (by decide)

private theorem p94_32_cost55_186 : Range (Verified 55) 186 188 :=
  fromFin (by decide +kernel)
theorem full55 : Full 55 := fromRange p94_32_cost55_186 (by decide) (by decide)

private theorem p94_32_cost56_186 : Range (Verified 56) 186 189 :=
  fromFin (by decide +kernel)
theorem full56 : Full 56 := fromRange p94_32_cost56_186 (by decide) (by decide)

theorem full57 : Full 57 := by decide +kernel
theorem full58 : Full 58 := by decide +kernel
theorem full59 : Full 59 := by decide +kernel
theorem full60 : Full 60 := by decide +kernel
theorem full61 : Full 61 := by decide +kernel
theorem full62 : Full 62 := by decide +kernel
theorem full63 : Full 63 := by decide +kernel
theorem full64 : Full 64 := by decide +kernel
theorem full65 : Full 65 := by decide +kernel
theorem full66 : Full 66 := by decide +kernel
theorem full67 : Full 67 := by decide +kernel
theorem full68 : Full 68 := by decide +kernel
theorem full69 : Full 69 := by decide +kernel
theorem full70 : Full 70 := by decide +kernel
theorem full71 : Full 71 := by decide +kernel
theorem full72 : Full 72 := by decide +kernel
theorem full73 : Full 73 := by decide +kernel
theorem full74 : Full 74 := by decide +kernel
theorem full75 : Full 75 := by decide +kernel
theorem full76 : Full 76 := by decide +kernel
theorem full77 : Full 77 := by decide +kernel
theorem full78 : Full 78 := by decide +kernel
theorem full79 : Full 79 := by decide +kernel
theorem full80 : Full 80 := by decide +kernel
theorem full81 : Full 81 := by decide +kernel
theorem full82 : Full 82 := by decide +kernel
theorem full83 : Full 83 := by decide +kernel
theorem full84 : Full 84 := by decide +kernel
theorem full85 : Full 85 := by decide +kernel
theorem full86 : Full 86 := by decide +kernel
theorem full87 : Full 87 := by decide +kernel
theorem full88 : Full 88 := by decide +kernel
private theorem p94_32_cost89_204 : Range (Verified 89) 204 205 :=
  fromFin (by decide +kernel)
theorem full89 : Full 89 := fromRange p94_32_cost89_204 (by decide) (by decide)

private theorem p94_32_cost90_204 : Range (Verified 90) 204 205 :=
  fromFin (by decide +kernel)
theorem full90 : Full 90 := fromRange p94_32_cost90_204 (by decide) (by decide)

private theorem p94_32_cost91_204 : Range (Verified 91) 204 206 :=
  fromFin (by decide +kernel)
theorem full91 : Full 91 := fromRange p94_32_cost91_204 (by decide) (by decide)

private theorem p94_32_cost92_204 : Range (Verified 92) 204 206 :=
  fromFin (by decide +kernel)
theorem full92 : Full 92 := fromRange p94_32_cost92_204 (by decide) (by decide)

private theorem p94_32_cost93_204 : Range (Verified 93) 204 207 :=
  fromFin (by decide +kernel)
theorem full93 : Full 93 := fromRange p94_32_cost93_204 (by decide) (by decide)

private theorem p94_32_cost94_204 : Range (Verified 94) 204 207 :=
  fromFin (by decide +kernel)
theorem full94 : Full 94 := fromRange p94_32_cost94_204 (by decide) (by decide)

private theorem p94_32_cost95_204 : Range (Verified 95) 204 207 :=
  fromFin (by decide +kernel)
theorem full95 : Full 95 := fromRange p94_32_cost95_204 (by decide) (by decide)

private theorem p94_32_cost96_204 : Range (Verified 96) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_32_cost96_209 : Range (Verified 96) 209 211 :=
  fromFin (by decide +kernel)
theorem full96 : Full 96 := fromRange (appendRange p94_32_cost96_204 p94_32_cost96_209) (by decide) (by decide)

private theorem p94_32_cost97_204 : Range (Verified 97) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_32_cost97_209 : Range (Verified 97) 209 212 :=
  fromFin (by decide +kernel)
theorem full97 : Full 97 := fromRange (appendRange p94_32_cost97_204 p94_32_cost97_209) (by decide) (by decide)

private theorem p94_32_cost98_204 : Range (Verified 98) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_32_cost98_209 : Range (Verified 98) 209 212 :=
  fromFin (by decide +kernel)
theorem full98 : Full 98 := fromRange (appendRange p94_32_cost98_204 p94_32_cost98_209) (by decide) (by decide)

private theorem p94_32_cost99_204 : Range (Verified 99) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_32_cost99_209 : Range (Verified 99) 209 212 :=
  fromFin (by decide +kernel)
theorem full99 : Full 99 := fromRange (appendRange p94_32_cost99_204 p94_32_cost99_209) (by decide) (by decide)

private theorem p94_32_cost100_204 : Range (Verified 100) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_32_cost100_209 : Range (Verified 100) 209 213 :=
  fromFin (by decide +kernel)
theorem full100 : Full 100 := fromRange (appendRange p94_32_cost100_204 p94_32_cost100_209) (by decide) (by decide)

private theorem p94_32_cost101_204 : Range (Verified 101) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_32_cost101_209 : Range (Verified 101) 209 213 :=
  fromFin (by decide +kernel)
theorem full101 : Full 101 := fromRange (appendRange p94_32_cost101_204 p94_32_cost101_209) (by decide) (by decide)

private theorem p94_32_cost102_204 : Range (Verified 102) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_32_cost102_209 : Range (Verified 102) 209 214 :=
  fromFin (by decide +kernel)
theorem full102 : Full 102 := fromRange (appendRange p94_32_cost102_204 p94_32_cost102_209) (by decide) (by decide)

private theorem p94_32_cost103_204 : Range (Verified 103) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_32_cost103_209 : Range (Verified 103) 209 214 :=
  fromFin (by decide +kernel)
theorem full103 : Full 103 := fromRange (appendRange p94_32_cost103_204 p94_32_cost103_209) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD104 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_33_cost104_204 : Range (Verified 104) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_33_cost104_209 : Range (Verified 104) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_33_cost104_214 : Range (Verified 104) 214 215 :=
  fromFin (by decide +kernel)
theorem full104 : Full 104 := fromRange (appendRange p94_33_cost104_204 (appendRange p94_33_cost104_209 p94_33_cost104_214)) (by decide) (by decide)

private theorem p94_33_cost105_204 : Range (Verified 105) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_33_cost105_209 : Range (Verified 105) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_33_cost105_214 : Range (Verified 105) 214 215 :=
  fromFin (by decide +kernel)
theorem full105 : Full 105 := fromRange (appendRange p94_33_cost105_204 (appendRange p94_33_cost105_209 p94_33_cost105_214)) (by decide) (by decide)

private theorem p94_33_cost106_204 : Range (Verified 106) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_33_cost106_209 : Range (Verified 106) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_33_cost106_214 : Range (Verified 106) 214 216 :=
  fromFin (by decide +kernel)
theorem full106 : Full 106 := fromRange (appendRange p94_33_cost106_204 (appendRange p94_33_cost106_209 p94_33_cost106_214)) (by decide) (by decide)

private theorem p94_33_cost107_204 : Range (Verified 107) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_33_cost107_209 : Range (Verified 107) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_33_cost107_214 : Range (Verified 107) 214 216 :=
  fromFin (by decide +kernel)
theorem full107 : Full 107 := fromRange (appendRange p94_33_cost107_204 (appendRange p94_33_cost107_209 p94_33_cost107_214)) (by decide) (by decide)

private theorem p94_33_cost108_204 : Range (Verified 108) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_33_cost108_209 : Range (Verified 108) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_33_cost108_214 : Range (Verified 108) 214 217 :=
  fromFin (by decide +kernel)
theorem full108 : Full 108 := fromRange (appendRange p94_33_cost108_204 (appendRange p94_33_cost108_209 p94_33_cost108_214)) (by decide) (by decide)

private theorem p94_33_cost109_204 : Range (Verified 109) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_33_cost109_209 : Range (Verified 109) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_33_cost109_214 : Range (Verified 109) 214 217 :=
  fromFin (by decide +kernel)
theorem full109 : Full 109 := fromRange (appendRange p94_33_cost109_204 (appendRange p94_33_cost109_209 p94_33_cost109_214)) (by decide) (by decide)

private theorem p94_33_cost110_204 : Range (Verified 110) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_33_cost110_209 : Range (Verified 110) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_33_cost110_214 : Range (Verified 110) 214 218 :=
  fromFin (by decide +kernel)
theorem full110 : Full 110 := fromRange (appendRange p94_33_cost110_204 (appendRange p94_33_cost110_209 p94_33_cost110_214)) (by decide) (by decide)

private theorem p94_33_cost111_204 : Range (Verified 111) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_33_cost111_209 : Range (Verified 111) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_33_cost111_214 : Range (Verified 111) 214 218 :=
  fromFin (by decide +kernel)
theorem full111 : Full 111 := fromRange (appendRange p94_33_cost111_204 (appendRange p94_33_cost111_209 p94_33_cost111_214)) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD112 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_34_cost112_204 : Range (Verified 112) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost112_209 : Range (Verified 112) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost112_214 : Range (Verified 112) 214 218 :=
  fromFin (by decide +kernel)
theorem full112 : Full 112 := fromRange (appendRange p94_34_cost112_204 (appendRange p94_34_cost112_209 p94_34_cost112_214)) (by decide) (by decide)

private theorem p94_34_cost113_204 : Range (Verified 113) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost113_209 : Range (Verified 113) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost113_214 : Range (Verified 113) 214 219 :=
  fromFin (by decide +kernel)
theorem full113 : Full 113 := fromRange (appendRange p94_34_cost113_204 (appendRange p94_34_cost113_209 p94_34_cost113_214)) (by decide) (by decide)

private theorem p94_34_cost114_204 : Range (Verified 114) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost114_209 : Range (Verified 114) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost114_214 : Range (Verified 114) 214 219 :=
  fromFin (by decide +kernel)
theorem full114 : Full 114 := fromRange (appendRange p94_34_cost114_204 (appendRange p94_34_cost114_209 p94_34_cost114_214)) (by decide) (by decide)

private theorem p94_34_cost115_204 : Range (Verified 115) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost115_209 : Range (Verified 115) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost115_214 : Range (Verified 115) 214 219 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost115_219 : Range (Verified 115) 219 220 :=
  fromFin (by decide +kernel)
theorem full115 : Full 115 := fromRange (appendRange (appendRange p94_34_cost115_204 p94_34_cost115_209) (appendRange p94_34_cost115_214 p94_34_cost115_219)) (by decide) (by decide)

private theorem p94_34_cost116_204 : Range (Verified 116) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost116_209 : Range (Verified 116) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost116_214 : Range (Verified 116) 214 219 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost116_219 : Range (Verified 116) 219 220 :=
  fromFin (by decide +kernel)
theorem full116 : Full 116 := fromRange (appendRange (appendRange p94_34_cost116_204 p94_34_cost116_209) (appendRange p94_34_cost116_214 p94_34_cost116_219)) (by decide) (by decide)

private theorem p94_34_cost117_204 : Range (Verified 117) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost117_209 : Range (Verified 117) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost117_214 : Range (Verified 117) 214 219 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost117_219 : Range (Verified 117) 219 221 :=
  fromFin (by decide +kernel)
theorem full117 : Full 117 := fromRange (appendRange (appendRange p94_34_cost117_204 p94_34_cost117_209) (appendRange p94_34_cost117_214 p94_34_cost117_219)) (by decide) (by decide)

private theorem p94_34_cost118_204 : Range (Verified 118) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost118_209 : Range (Verified 118) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost118_214 : Range (Verified 118) 214 219 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost118_219 : Range (Verified 118) 219 221 :=
  fromFin (by decide +kernel)
theorem full118 : Full 118 := fromRange (appendRange (appendRange p94_34_cost118_204 p94_34_cost118_209) (appendRange p94_34_cost118_214 p94_34_cost118_219)) (by decide) (by decide)

private theorem p94_34_cost119_204 : Range (Verified 119) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost119_209 : Range (Verified 119) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost119_214 : Range (Verified 119) 214 219 :=
  fromFin (by decide +kernel)
private theorem p94_34_cost119_219 : Range (Verified 119) 219 222 :=
  fromFin (by decide +kernel)
theorem full119 : Full 119 := fromRange (appendRange (appendRange p94_34_cost119_204 p94_34_cost119_209) (appendRange p94_34_cost119_214 p94_34_cost119_219)) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayD120 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 450000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_35_cost120_204 : Range (Verified 120) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_35_cost120_209 : Range (Verified 120) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_35_cost120_214 : Range (Verified 120) 214 219 :=
  fromFin (by decide +kernel)
private theorem p94_35_cost120_219 : Range (Verified 120) 219 222 :=
  fromFin (by decide +kernel)
theorem full120 : Full 120 := fromRange (appendRange (appendRange p94_35_cost120_204 p94_35_cost120_209) (appendRange p94_35_cost120_214 p94_35_cost120_219)) (by decide) (by decide)

private theorem p94_35_cost121_204 : Range (Verified 121) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_35_cost121_209 : Range (Verified 121) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_35_cost121_214 : Range (Verified 121) 214 219 :=
  fromFin (by decide +kernel)
private theorem p94_35_cost121_219 : Range (Verified 121) 219 223 :=
  fromFin (by decide +kernel)
theorem full121 : Full 121 := fromRange (appendRange (appendRange p94_35_cost121_204 p94_35_cost121_209) (appendRange p94_35_cost121_214 p94_35_cost121_219)) (by decide) (by decide)

private theorem p94_35_cost122_204 : Range (Verified 122) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_35_cost122_209 : Range (Verified 122) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_35_cost122_214 : Range (Verified 122) 214 219 :=
  fromFin (by decide +kernel)
private theorem p94_35_cost122_219 : Range (Verified 122) 219 223 :=
  fromFin (by decide +kernel)
theorem full122 : Full 122 := fromRange (appendRange (appendRange p94_35_cost122_204 p94_35_cost122_209) (appendRange p94_35_cost122_214 p94_35_cost122_219)) (by decide) (by decide)

private theorem p94_35_cost123_204 : Range (Verified 123) 204 209 :=
  fromFin (by decide +kernel)
private theorem p94_35_cost123_209 : Range (Verified 123) 209 214 :=
  fromFin (by decide +kernel)
private theorem p94_35_cost123_214 : Range (Verified 123) 214 219 :=
  fromFin (by decide +kernel)
private theorem p94_35_cost123_219 : Range (Verified 123) 219 224 :=
  fromFin (by decide +kernel)
theorem full123 : Full 123 := fromRange (appendRange (appendRange p94_35_cost123_204 p94_35_cost123_209) (appendRange p94_35_cost123_214 p94_35_cost123_219)) (by decide) (by decide)


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayTall -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option Elab.async false

theorem fullFrom30_30 : Range Full 30 40 := by
  intro s ha hb
  by_cases h30 : s=30
  · subst s;exact full30
  by_cases h31 : s=31
  · subst s;exact full31
  by_cases h32 : s=32
  · subst s;exact full32
  by_cases h33 : s=33
  · subst s;exact full33
  by_cases h34 : s=34
  · subst s;exact full34
  by_cases h35 : s=35
  · subst s;exact full35
  by_cases h36 : s=36
  · subst s;exact full36
  by_cases h37 : s=37
  · subst s;exact full37
  by_cases h38 : s=38
  · subst s;exact full38
  have he : s=39 := by omega
  subst s;exact full39

theorem fullFrom30_40 : Range Full 40 50 := by
  intro s ha hb
  by_cases h40 : s=40
  · subst s;exact full40
  by_cases h41 : s=41
  · subst s;exact full41
  by_cases h42 : s=42
  · subst s;exact full42
  by_cases h43 : s=43
  · subst s;exact full43
  by_cases h44 : s=44
  · subst s;exact full44
  by_cases h45 : s=45
  · subst s;exact full45
  by_cases h46 : s=46
  · subst s;exact full46
  by_cases h47 : s=47
  · subst s;exact full47
  by_cases h48 : s=48
  · subst s;exact full48
  have he : s=49 := by omega
  subst s;exact full49

theorem fullFrom30_50 : Range Full 50 60 := by
  intro s ha hb
  by_cases h50 : s=50
  · subst s;exact full50
  by_cases h51 : s=51
  · subst s;exact full51
  by_cases h52 : s=52
  · subst s;exact full52
  by_cases h53 : s=53
  · subst s;exact full53
  by_cases h54 : s=54
  · subst s;exact full54
  by_cases h55 : s=55
  · subst s;exact full55
  by_cases h56 : s=56
  · subst s;exact full56
  by_cases h57 : s=57
  · subst s;exact full57
  by_cases h58 : s=58
  · subst s;exact full58
  have he : s=59 := by omega
  subst s;exact full59

theorem fullFrom30_60 : Range Full 60 70 := by
  intro s ha hb
  by_cases h60 : s=60
  · subst s;exact full60
  by_cases h61 : s=61
  · subst s;exact full61
  by_cases h62 : s=62
  · subst s;exact full62
  by_cases h63 : s=63
  · subst s;exact full63
  by_cases h64 : s=64
  · subst s;exact full64
  by_cases h65 : s=65
  · subst s;exact full65
  by_cases h66 : s=66
  · subst s;exact full66
  by_cases h67 : s=67
  · subst s;exact full67
  by_cases h68 : s=68
  · subst s;exact full68
  have he : s=69 := by omega
  subst s;exact full69

theorem fullFrom30_70 : Range Full 70 80 := by
  intro s ha hb
  by_cases h70 : s=70
  · subst s;exact full70
  by_cases h71 : s=71
  · subst s;exact full71
  by_cases h72 : s=72
  · subst s;exact full72
  by_cases h73 : s=73
  · subst s;exact full73
  by_cases h74 : s=74
  · subst s;exact full74
  by_cases h75 : s=75
  · subst s;exact full75
  by_cases h76 : s=76
  · subst s;exact full76
  by_cases h77 : s=77
  · subst s;exact full77
  by_cases h78 : s=78
  · subst s;exact full78
  have he : s=79 := by omega
  subst s;exact full79

theorem fullFrom30_80 : Range Full 80 90 := by
  intro s ha hb
  by_cases h80 : s=80
  · subst s;exact full80
  by_cases h81 : s=81
  · subst s;exact full81
  by_cases h82 : s=82
  · subst s;exact full82
  by_cases h83 : s=83
  · subst s;exact full83
  by_cases h84 : s=84
  · subst s;exact full84
  by_cases h85 : s=85
  · subst s;exact full85
  by_cases h86 : s=86
  · subst s;exact full86
  by_cases h87 : s=87
  · subst s;exact full87
  by_cases h88 : s=88
  · subst s;exact full88
  have he : s=89 := by omega
  subst s;exact full89

theorem fullFrom30_90 : Range Full 90 100 := by
  intro s ha hb
  by_cases h90 : s=90
  · subst s;exact full90
  by_cases h91 : s=91
  · subst s;exact full91
  by_cases h92 : s=92
  · subst s;exact full92
  by_cases h93 : s=93
  · subst s;exact full93
  by_cases h94 : s=94
  · subst s;exact full94
  by_cases h95 : s=95
  · subst s;exact full95
  by_cases h96 : s=96
  · subst s;exact full96
  by_cases h97 : s=97
  · subst s;exact full97
  by_cases h98 : s=98
  · subst s;exact full98
  have he : s=99 := by omega
  subst s;exact full99

theorem fullFrom30_100 : Range Full 100 110 := by
  intro s ha hb
  by_cases h100 : s=100
  · subst s;exact full100
  by_cases h101 : s=101
  · subst s;exact full101
  by_cases h102 : s=102
  · subst s;exact full102
  by_cases h103 : s=103
  · subst s;exact full103
  by_cases h104 : s=104
  · subst s;exact full104
  by_cases h105 : s=105
  · subst s;exact full105
  by_cases h106 : s=106
  · subst s;exact full106
  by_cases h107 : s=107
  · subst s;exact full107
  by_cases h108 : s=108
  · subst s;exact full108
  have he : s=109 := by omega
  subst s;exact full109

theorem fullFrom30_110 : Range Full 110 120 := by
  intro s ha hb
  by_cases h110 : s=110
  · subst s;exact full110
  by_cases h111 : s=111
  · subst s;exact full111
  by_cases h112 : s=112
  · subst s;exact full112
  by_cases h113 : s=113
  · subst s;exact full113
  by_cases h114 : s=114
  · subst s;exact full114
  by_cases h115 : s=115
  · subst s;exact full115
  by_cases h116 : s=116
  · subst s;exact full116
  by_cases h117 : s=117
  · subst s;exact full117
  by_cases h118 : s=118
  · subst s;exact full118
  have he : s=119 := by omega
  subst s;exact full119

theorem fullFrom30_120 : Range Full 120 124 := by
  intro s ha hb
  by_cases h120 : s=120
  · subst s;exact full120
  by_cases h121 : s=121
  · subst s;exact full121
  by_cases h122 : s=122
  · subst s;exact full122
  have he : s=123 := by omega
  subst s;exact full123

theorem fullFrom30 : Range Full 30 124 :=
  (appendRange (appendRange (appendRange fullFrom30_30 fullFrom30_40) (appendRange fullFrom30_50 (appendRange fullFrom30_60 fullFrom30_70))) (appendRange (appendRange fullFrom30_80 fullFrom30_90) (appendRange fullFrom30_100 (appendRange fullFrom30_110 fullFrom30_120))))


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidRayLong -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near FineGate GateCount
set_option maxHeartbeats 24000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {a b β ξ c y w : ℝ} {next : Bool}

theorem stop_prefix {p : Parameters} (hp : p.σ=5) {s j : ℕ} (hs : s < 124)
    {m L β ξ c : ℝ} (hc : RowCode s m L β ξ c) (hj : stop s ≤ j) :
    ¬ PrefixOK p s j L ξ c :=
  stop_cell hp (all_good hs) hc hj


theorem restrict (hp : p.σ=5) (hc : RowCode s a b β ξ c)
    (hn : Necessary p next s i j k a b β ξ c y w) : j < stop s :=
  lt_of_not_ge fun hj => stop_prefix hp hn.indices.1 hc hj hn.cuts

theorem rejects (hp : p.σ=5) (hc : RowCode s a b β ξ c)
    (hn : Necessary p next s i j k a b β ξ c y w)
    (hb : Full s) (hl : minimum s ≤ j) (hd : j+step s ≤ i) : False := by
  have hm := restrict hp hc hn
  have hv : Verified s (minimum s+(j-minimum s)) := hb ⟨j-minimum s,by omega⟩
  rw [Nat.add_sub_of_le hl] at hv
  have hd' : pt (25*step s) ≤ floorD i j := by
    have h : (j:ℝ)+step s ≤ i := by exact_mod_cast hd
    unfold floorD node pt
    push_cast
    linarith only [h]
  have hh : 0.04*(pt (25*step s))^2 ≤ minPrice i j k := by
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_add_of_nonneg_left (by unfold floorV;positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold pt;positivity)
      (hd'.trans ((le_max_left _ _).trans (le_max_left _ _))) 2) (by norm_num)
  have cost := floor_cost hp (l:=centerLo s+node j) le_rfl (by unfold pt;positivity) hh
  rw [cone_cost_mean hp] at cost
  have hw := (cost.trans hn.cone).trans ((le_add_of_nonneg_right hn.nonneg).trans hn.trial)
  exact not_lt.mpr hw (group_price hp hv hc)

theorem late_length (hp : p.σ=5) (hc : RowCode s a b β ξ c) (hs : 30 ≤ s)
    (hn : Necessary p next s i j k a b β ξ c y w) :
    27*(i+1) < 27*j+lengthMilli s i := by
  by_contra! h
  obtain ⟨hl,hd⟩ := range_of_length hn h
  exact rejects hp hc hn (fullFrom30 s hs hn.indices.1) hl hd

private theorem p94_37_short_stops : ∀ s : Fin 30, stop s.val ≤ 182 := by decide +kernel

theorem upper_displacement (hp : p.σ=5) (hc : RowCode s a b β ξ c)
    (hn : Necessary p next s i j k a b β ξ c y w) : i < j+225 := by
  by_cases he : 30 ≤ s
  · have h := late_length hp hc he hn
    unfold lengthMilli at h
    split_ifs at h <;> omega
  have hstop : stop s ≤ 182 := p94_37_short_stops ⟨s,by omega⟩
  have hj := restrict hp hc hn
  have hcap := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have hr := risk_max s j
  by_contra! hi
  have hd := Nat.mul_le_mul (show 225 ≤ GateCount.base i j by unfold GateCount.base;omega)
    (show 225 ≤ GateCount.base i j by unfold GateCount.base;omega)
  have hu := Nat.mul_le_mul (show j+1 ≤ 182 by omega) (show j+1 ≤ 182 by omega)
  omega

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray

open Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- V14NewRapidCeiling -/
section

/-! The trial upper bound and strict cone inversion of V14RiskCap,
using the checked observation and tail estimates of the Ray modules. -/
set_option Elab.async false

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.RayCap
set_option maxHeartbeats 6800000
set_option maxRecDepth 25000

def thousand (x : F) := 1000*x.top/x.bot
def root (x : F) := Nat.sqrt (1000000*x.top/x.bot)

/-- Round up after scaling. The strict inequality is also valid at exact
integer points. -/
theorem round_up (x : F) : x.val < pt (thousand x + 1) := by
  have hn : 1000*x.top < (thousand x+1)*x.bot :=
    (Nat.div_lt_iff_lt_mul x.pos).mp (Nat.lt_succ_self _)
  have h := Nat.cast_lt (α:=ℝ) |>.mpr hn
  push_cast at h
  rw [F.val,pt,div_lt_div_iff₀ (bottom_pos x) (by norm_num)]
  push_cast
  linarith only [h]

theorem root_up (x : F) : x.val < (pt (root x+1))^2 := by
  have hn : 1000000*x.top < ((root x+1)*(root x+1))*x.bot :=
    (Nat.div_lt_iff_lt_mul x.pos).mp (Nat.lt_succ_sqrt _)
  have h := Nat.cast_lt (α:=ℝ) |>.mpr hn
  push_cast at h
  rw [F.val,pt,div_pow,div_lt_div_iff₀ (bottom_pos x) (by norm_num)]
  push_cast
  linarith only [h]

def first (a r : F) := thousand a + root r
def height (a r : F) := (thousand a+1) + (root r+1)

theorem height_sq {a r : F} {x : ℝ} (ha : x ≤ a.val) :
    r.val < (pt (height a r) - x)^2 := by
  have h := ha.trans_lt (round_up a)
  apply (root_up r).trans_le
  apply pow_le_pow_left₀ (by unfold pt;positivity)
  rw [height,sum_val (thousand a+1) (root r+1)]
  linarith only [h]

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.RayCap
end

section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.RayCap
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000

/-- Only the hypotheses of the observation estimate. Unlike the earlier
`refined` test no conclusion about the cost or cone is assumed. -/
def Window (A q v m n : ℕ) : Prop :=
  (0 < loE (jump (A+1500) (A+q)+1) ∧ 0 < loE (jump (A+3000) (A+q)+1)) ∧
  (3000 ≤ q ∧ 7000 ≤ v ∧ m ≤ n ∧ n ≤ 1650 ∧ tick n ≥ 1000+q/5 ∧ v ≥ 1000+tick m)

instance (A q v m n : ℕ) : Decidable (Window A q v m n) := by
  unfold Window; infer_instance

-- Reuse the pointwise upper estimates with the independent hypotheses.
variable {p : Parameters} {l A q L v m n : ℕ}
theorem window_sum (hc : Guarded l A q L v) (hf : Window A q v m n)
    (R S T U : F)
    (hr : firstMass p (pt A) (pt q) (pt L) ≤ R.val)
    (hs : secondMass p (pt A) (pt q) ≤ S.val)
    (ht : tail p (pt A+1.5)/tail p (pt A+pt q) ≤ T.val)
    (hu : tail p (pt A+3)/tail p (pt A+pt q) ≤ U.val) :
    (∑ i ∈ Finset.range (n-m), 0.01*obsCap 0.46 (pt v)
      (envelope p (pt A) (pt q) (pt L) (obs (m+i)))
      (coverB (pt v) (obs (m+i))) (obs (m+i))) ≤
      (frac (fineSum R S T U (q/5) v m n) (100000000*denom)).val := by
  have hd := grid_of_guarded hc
  obtain ⟨_,_,⟨_,_,_,hq,_⟩⟩ := hc
  obtain ⟨_,hl,hv,_⟩ := hf
  have hq' : pt q ∈ Icc (3:ℝ) 5.75 := by
    have h₁ : (3000:ℝ) ≤ q := by exact_mod_cast hl
    have h₂ : (q:ℝ) ≤ 5750 := by exact_mod_cast hq
    unfold pt
    constructor <;> linarith
  have he : 0 < denom := by exact_mod_cast dpos
  rw [val_frac _ (Nat.mul_pos (by decide) he),Nat.cast_mul,Nat.cast_ofNat,fineSum,sumN_eq,
    Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := envelope_pos p (pt A) (obs (m+i))
    (show pt q ∈ Icc (0:ℝ) 5.75 from ⟨by unfold pt;positivity,hq'.2⟩)
    (show 0 ≤ pt L by unfold pt;positivity)
  have hz := price_val (y:=tick (m+i)) hh (positive_bell _) (read_mix hq' hd hr hs ht hu (m+i))
    (covering_val (m+i) v) hv
  rw [tick_value] at hz
  exact hz

theorem window_cost (hp : p.σ=5) (hc : Guarded l A q L v) (hf : Window A q v m n) :
    obsTable 0.46 (pt v) (envelope p (pt A) (pt q) (pt L)) (coverB (pt v)) ≤
      (fineTable A q L v m n).val := by
  have hq5 := grid_of_guarded hc
  have bound := window_sum (p:=p) hc hf
  obtain ⟨⟨he,hf'⟩,_,⟨hvu,_,_,hqu,hl,_,ha,_⟩⟩ := hc
  obtain ⟨⟨ht,hu⟩,hql,hvl,hm,hn,hd,hv⟩ := hf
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
  have hmid := bound _ _ _ _ hR hS hT hU
  have htails := Ray.gate_tails_val hR hS hT hU (show tick m < v by omega)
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
  apply (RayProof.gate_bill p hQ (show 0 ≤ pt L by unfold pt;positivity) hm hn hev hed).trans
  have hleft := side_price (show 0<v-1500 by omega)
  have hright := side_price (show 0<18000-v by omega)
  rw [delta_val (show 1500 ≤ v by omega),show pt 1500=1.5 by norm_num [pt]] at hleft
  rw [delta_val hvu.le,show pt 18000=18 by norm_num [pt]] at hright
  simp only [fineTable,val_plus]
  exact add_le_add (add_le_add (add_le_add hmid htails) hleft) hright

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.RayCap
end
end

section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.RayCap
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
variable {p : Parameters} {r y t : ℕ} {u : ℝ}

/-- B measures the entire trial bill in units of 0.04. The first
approximation omits the nonnegative cost of the right-hand tail. -/
def offset (r : ℕ) : F := hiH r - g r
def target (r : ℕ) (B : F) : F :=
  B + hiH r * hiH r - (k 25 + g r * hiH r)
def guess (r : ℕ) (B : F) : ℕ := first (offset r) (target r B)
def adjusted (r : ℕ) (B : F) : F :=
  target r B + charge r (r+guess r B)
def roof (r : ℕ) (B : F) : ℕ :=
  max (guess r B) (height (offset r) (adjusted r B))

private theorem p94_38_pt_mono (hy : y ≤ t) : pt y ≤ pt t :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr hy) (by norm_num)

theorem right_order (hp : p.σ=5) (hy : y ≤ t) :
    rightEffort p (pt r) (pt t) ≤ rightEffort p (pt r) (pt y) := by
  have hn : 0 ≤ pt y := by unfold pt;positivity
  have ht := p94_38_pt_mono hy
  unfold rightEffort
  dsimp only
  rw [←trial_right hp _ hn,←trial_right hp _ (hn.trans ht)]
  apply cond_le (right_integrable p (pt r) (pt t)) (right_integrable p (pt r) (pt y))
  intro x
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_left ht _) le_rfl) _

theorem cone_lower (hp : p.σ=5) (hr : 0 < r) (hy : y ≤ t) :
    25+(pt r + pt t)^2 - (hiH r).val * (pt r + 2*pt t) -
      (charge r (r+y)).val ≤ leftEffort p (pt r) (pt t) := by
  have hc := (right_order (r:=r) hp hy).trans (charge_upper hp hr
    (show r ≤ r+y by omega) (sum_val r y).symm)
  have hh := mul_le_mul_of_nonneg_right (high_rate hp hr)
    (show 0 ≤ pt r + 2*pt t by unfold pt;positivity)
  rw [left_identity p (sum_val r t).symm,common_value,sum_val]
  ring_nf at hh ⊢
  linarith only [hc,hh]

theorem height_le {B : F} :
    (adjusted r B).val < (pt (roof r B) - ((hiH r).val - pt r))^2 := by
  have hu : (hiH r).val - pt r ≤ (offset r).val := by
    have h := val_minus (hiH r) (g r)
    rw [val_g] at h
    exact h
  have ho := (hu.trans_lt (round_up (offset r))).le
  apply (height_sq (r:=adjusted r B) hu).trans_le
  apply pow_le_pow_left₀ _ (sub_le_sub_right (p94_38_pt_mono (le_max_right _ _)) _) 2
  rw [height,sum_val]
  have hn : 0 ≤ pt (root (adjusted r B)+1) := by unfold pt;positivity
  linarith only [ho,hn]

/-- Completing the square gives one strict cone bound per signal column.
No numerical comparison with the final risk index is needed here. -/
theorem cone (hp : p.σ=5) (hr : 0 < r) (B : F) (hu : 25*u ≤ B.val) :
    u < 0.04 * leftEffort p (pt r) (pt (roof r B)) := by
  have h₁ := cone_lower hp hr (show guess r B ≤ roof r B from le_max_left _ _)
  have h₂ := height_le (r:=r) (B:=B)
  have h₃ := val_minus (B + hiH r * hiH r) (k 25 + g r * hiH r)
  rw [val_plus,val_times,val_plus,val_k,Nat.cast_ofNat,val_times,
    show (g r).val = pt r from val_g r] at h₃
  change B.val + (hiH r).val*(hiH r).val -
    (25 + pt r * (hiH r).val) ≤ (target r B).val at h₃
  rw [adjusted,val_plus] at h₂
  ring_nf at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,hu]

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.RayCap
end
end

section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.RayCap
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
variable {p : Parameters} {l A q L v m n : ℕ} {ξ c : ℝ}

/-- Upper bound on 25 times the bill with the radius capped at 0.46. -/
def allowance (l A q L v m n : ℕ) :=
  charge (l+q-25) (l+v-25) + common (A+v+25) + k 25 * fineTable A q L v m n -
    reward (A+q) (A+v+25)

theorem budget (hp : p.σ=5) (hg : Guarded l A q L v) (hw : Window A q v m n)
    (hv : b0 (pt A) (pt q) ξ = pt v) (hr : c ∈ Icc (0:ℝ) 0.46) :
    25 * bill p (pt l) (pt A) (pt q-0.025) (pt q) (pt L) ξ c ≤
      (allowance l A q L v m n).val := by
  have ht := window_cost hp hg hw
  obtain ⟨_,_,⟨_,h₀,h₁,h₂,_,hl,ha,_⟩⟩ := hg
  have hv' : 0 ≤ b0 (pt A) (pt q) ξ := by rw [hv];unfold pt;positivity
  have hq : pt q ∈ Icc (0:ℝ) 5.75 := by
    have : (q:ℝ) ≤ 5750 := by exact_mod_cast h₂
    unfold pt
    exact ⟨by positivity,by linarith only [this]⟩
  refine (mul_le_mul_of_nonneg_left
    (Ray.radius_bound _ _ _ _ _ _ _ hr hv' (by unfold pt;positivity) hq) (by norm_num)).trans ?_
  simp only [bill,hv]
  have he : pt l+(pt q-0.025) = pt (l+q-25) := by
    rw [delta_val (by omega),sum_val,show pt 25=0.025 by norm_num [pt]]
    ring
  have hu : rightEffort p (pt l+(pt q-0.025)) (pt v-pt q) ≤ (charge (l+q-25) (l+v-25)).val := by
    rw [he]
    apply charge_upper hp (by omega) (by omega)
    rw [delta_val (by omega),delta_val (by omega),sum_val,sum_val]
    ring
  have hy : leftEffort p (pt A+pt q) (pt v-(pt q-0.025)) ≤
      (common (A+v+25)).val - (reward (A+q) (A+v+25)).val := by
    rw [←sum_val]
    apply left_upper hp (by omega) (by omega)
    · rw [sum_val,sum_val,sum_val,show pt 25=0.025 by norm_num [pt]]
      ring
    have hh : (q:ℝ) ≤ v := by exact_mod_cast h₀
    unfold pt;linarith only [hh]
  apply le_trans _ (val_minus
    (charge (l+q-25) (l+v-25) + common (A+v+25) + k 25 * fineTable A q L v m n)
    (reward (A+q) (A+v+25)))
  rw [val_plus,val_plus,val_times,val_k,Nat.cast_ofNat]
  linarith only [hu,hy,ht]

theorem strict_bill (hp : p.σ=5) (hg : Guarded l A q L v) (hw : Window A q v m n)
    (hv : b0 (pt A) (pt q) ξ = pt v) (hr : c ∈ Icc (0:ℝ) 0.46) :
    bill p (pt l) (pt A) (pt q-0.025) (pt q) (pt L) ξ c <
      0.04 * leftEffort p (pt l+(pt q-0.025)) (pt (roof (l+q-25) (allowance l A q L v m n))) := by
  have hq := hg.2.2.2.2.1
  have he : pt l+(pt q-0.025) = pt (l+q-25) := by
    rw [delta_val (by omega),sum_val,show pt 25=0.025 by norm_num [pt]]
    ring
  rw [he]
  exact cone hp (by omega) _ (budget hp hg hw hv hr)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.RayCap
end
end

section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.RayCap
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
variable {p : Parameters} {s j x L T : ℕ} {u c : ℝ}

def endpoint (j : ℕ) := 25*(j+1)
def signal (s j x : ℕ) := 5980 + 15*(s+1)+8*(j+1)-x
def beginWindow (s j : ℕ) := 120+(3*s)/2+j/3

def raw (l A q L v m n : ℕ) :=
  if Guarded l A q L v ∧ Window A q v m n then roof (l+q-25) (allowance l A q L v m n)
  else 10000

def sample (s j L x : ℕ) :=
  raw (start s) (start s+250) (endpoint j) L (signal s j x)
    (beginWindow s j) (beginWindow s j+225)

def limit (s j : ℕ) :=
  let t := sample s j (length (start s+250)) 0
  if s < 40 then max (max (sample s j 2700 250) (sample s j 3650 150)) t else t

theorem signal_eq (s j x : ℕ) (hx : x ≤ 250) :
    b0 (pt (start s+250)) (pt (endpoint j)) (pt x) = pt (signal s j x) := by
  unfold b0 pt start endpoint signal
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem endpoint_eq (j : ℕ) : pt (endpoint j) = node j+0.025 := by
  unfold pt endpoint node
  push_cast
  ring

theorem sample_cost (hp : p.σ=5) (hx : x ≤ 250) (hr : c ∈ Icc (0:ℝ) 0.46)
    (hT : sample s j L x ≤ T) (ht : T < 10000) (hs : 0.04*(pt T)^2 ≤ u) :
    bill p (centerLo s) (centerHi s) (node j) (node j+0.025) (pt L) (pt x) c <
      coneMean p (centerLo s+node j) u := by
  unfold sample raw at hT
  split at hT
  · rename_i h
    have hb := strict_bill hp h.1 h.2 (signal_eq s j x hx) hr
    rw [pt_high,pt_start,endpoint_eq,add_sub_cancel_right] at hb
    refine hb.trans_le (floor_cost hp le_rfl (by unfold pt;positivity) (le_trans ?_ hs))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hT) (by norm_num)) 2) (by norm_num)
  exact (Nat.not_le.mpr ht hT).elim

theorem band_cost (hp : p.σ=5) {a b β ξ : ℝ}
    (hc : RowCode s a b β ξ c) (ht : limit s j < 10000)
    (hs : 0.04*(pt (limit s j))^2 ≤ u) :
    bill p (centerLo s) (centerHi s) (node j) (node j+0.025) b ξ c <
      coneMean p (centerLo s+node j) u := by
  have h : sample s j (length (start s+250)) 0 ≤ limit s j := by
    dsimp only [limit]
    split
    · exact le_max_right _ _
    exact le_rfl
  have he := sample_cost hp (by decide) (by norm_num : (0.46:ℝ) ∈ Icc (0:ℝ) 0.46) h ht hs
  rw [pt_length,pt_high,show pt 0=0 by norm_num [pt]] at he
  cases hc with
  | short h₀ =>
    have hl : sample s j 2700 250 ≤ limit s j := by
      simp only [limit,if_pos h₀]
      exact (le_max_left _ _).trans (le_max_left _ _)
    have hh := sample_cost hp (by decide) (by norm_num : (0.26:ℝ) ∈ Icc (0:ℝ) 0.46) hl ht hs
    rw [show pt 2700=2.7 by norm_num [pt],show pt 250=0.25 by norm_num [pt]] at hh
    exact hh
  | medium h₀ =>
    have hl : sample s j 3650 150 ≤ limit s j := by
      simp only [limit,if_pos h₀]
      exact (le_max_right _ _).trans (le_max_left _ _)
    have hh := sample_cost hp (by decide) (by norm_num : (0.35:ℝ) ∈ Icc (0:ℝ) 0.46) hl ht hs
    rw [show pt 3650=3.65 by norm_num [pt],show pt 150=0.15 by norm_num [pt]] at hh
    exact hh
  | long _ | middle _ _ | late _ => exact he

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.RayCap
end
end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.RayCap
open Finset Saving.Near GateCount
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000
variable {p : Parameters} {s i j k t f g : ℕ} {m L β ξ c : ℝ} {next : Bool}

/-- First risk level that is incompatible with a height t/1000. -/
def boundary (t i j : ℕ) :=
  if t^2 ≤ 500*j^2 then 0 else (t^2+249999-625*(base i j)^2)/250000

def last (next : Bool) (s i j : ℕ) :=
  let t := Calc.RayCap.limit s j
  if t < 10000 then min (hi next s i j) (boundary t i j) else hi next s i j

theorem last_le : last next s i j ≤ hi next s i j := by
  unfold last
  dsimp only
  split
  · exact min_le_left _ _
  exact le_rfl

theorem distance (i j : ℕ) :
    (base i j : ℝ)/40 ≤ max (max (floorD i j) (-floorD i j-0.025)) 0 := by
  apply le_max_of_le_left
  by_cases h : j ≤ i
  · apply le_max_of_le_left
    rw [base,Nat.sub_eq_zero_of_le (show j ≤ i+1 by omega),Nat.add_zero,Nat.cast_sub h]
    unfold floorD node
    linarith
  apply le_max_of_le_right
  rw [base,Nat.sub_eq_zero_of_le (show i ≤ j by omega),Nat.zero_add,
    Nat.cast_sub (show i+1 ≤ j by omega)]
  unfold floorD node
  push_cast
  linarith

theorem price (hk : boundary t i j ≤ k) : 0.04*(Calc.pt t)^2 ≤ minPrice i j k := by
  unfold boundary at hk
  split at hk
  · rename_i hc
    have h := Nat.cast_le (α:=ℝ) |>.mpr hc
    push_cast at h
    unfold minPrice
    apply le_max_of_le_left
    unfold node Calc.pt
    linarith only [h]
  have hn : t^2 ≤ 250000*k+625*(base i j)^2 := by omega
  have h := Nat.cast_le (α:=ℝ) |>.mpr hn
  push_cast at h
  have hd := pow_le_pow_left₀ (by positivity) (distance i j) 2
  unfold minPrice
  apply le_max_of_le_right
  unfold floorV minEffort Calc.pt
  linarith only [h,hd]

theorem closed (hp : p.σ=5) (hc : RowCode s m L β ξ c)
    (ht : Calc.RayCap.limit s j < 10000) (hk : boundary (Calc.RayCap.limit s j) i j ≤ f) :
    Covered p next s i j f g m L β ξ c := by
  apply solved hp
  refine Or.inr (Or.inr (Or.inl ?_))
  rw [budget,charge,←cone_cost_mean hp]
  exact Calc.RayCap.band_cost hp hc ht (price hk)

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.RayCap
end

open Wits.Gaussian.V14.Geo.OuterTrial
end

/- V14NewRapidGain -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Calc.RayCap (thousand round_up)
set_option maxHeartbeats 7200000
set_option maxRecDepth 26000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k r d a b u h C : ℕ} {next : Bool}

def radius (s j : ℕ) := 10000+250*s+25*j
def width (i j : ℕ) := 25*(i-j)
def extra (q : Quote) (d : ℕ) := Nat.sqrt (d^2+250000*(q.k+1)+25)+1-d
def shift (d a : ℕ) := 250*((d+a-50)/250)
def leftRate (r : ℕ) := thousand (Calc.hiH r)+1-r
def rightRate (r : ℕ) := thousand (Calc.loH (r+275))
def rightCost (r d a : ℕ) := thousand (Calc.charge r (r+shift d a))+1

def Strict (q : Quote) (k r d a u h C : ℕ) : Prop :=
  1000000*k*q.l + 100000000*q.p +
    Saving.Hard.Price.scale*(200*q.j*(d+r+300)+2500*q.j^2+8*(a+10)*u+20000*C) <
  1000000*k*Saving.Hard.Price.scale + Saving.Hard.Price.scale*(200*q.j*h)

def Hit (q : Quote) (next : Bool) (s i j k a : ℕ) : Prop :=
  let r := radius s j
  let d := width i j
  35 ≤ q.m ∧ 20*q.m ≤ FineGate.Force.spanGap i j ∧ j ≤ i ∧ i ≤ 416 ∧
  k ≤ q.k ∧ (next → k < 35) ∧
  50 ≤ d+a ∧ d+a ≤ 8000 ∧ 250000*(q.k+1)+25+d^2 ≤ (d+a)^2 ∧
  Strict q k r d a (leftRate r) (rightRate r) (rightCost r d a)

instance (q : Quote) (next : Bool) (s i j k a : ℕ) : Decidable (Hit q next s i j k a) := by
  unfold Hit Strict
  infer_instance

theorem scalar (hm : Strict q k r d a u h C) :
    0 < (1-asDyadic q.l)*floorV k-asDyadic q.p-
      0.08*((q.j:ℝ)/40)*(pt d+0.025-(pt h-pt (r+275)))-
      0.04*((q.j:ℝ)/40)^2-(0.08*(pt a+0.01)*pt u+0.20*pt C) := by
  have hn := Nat.cast_lt (α:=ℝ) |>.mpr hm
  unfold asDyadic floorV pt
  norm_num [Saving.Hard.Price.scale] at hn
  push_cast
  linarith only [hn]

theorem round_down (x : Calc.F) : pt (thousand x) ≤ x.val := by
  have hn : thousand x*x.bot ≤ 1000*x.top := Nat.div_mul_le_self _ _
  have he := Nat.cast_le (α:=ℝ) |>.mpr hn
  push_cast at he
  rw [pt,Calc.F.val,div_le_div_iff₀ (by norm_num) (Calc.bottom_pos x)]
  linarith only [he]

theorem rate_left (hp : p.σ=5) (hr : 0 < r) :
    Calc.rate p (pt r)-pt r ≤ pt (leftRate r) := by
  have hh := (Calc.high_rate hp hr).trans (round_up _).le
  have hs : thousand (Calc.hiH r)+1 ≤ leftRate r+r := by unfold leftRate;omega
  have he : pt (thousand (Calc.hiH r)+1) ≤ pt (leftRate r+r) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by norm_num)
  rw [Calc.sum_val (leftRate r) r] at he
  linarith only [hh,he]

theorem rate_right (hp : p.σ=5) (r : ℕ) :
    pt (rightRate r) ≤ Calc.rate p (pt (r+275)) :=
  (round_down _).trans (Calc.low_rate hp (by omega))

theorem tail_price (hp : p.σ=5) (hr : 0 < r) (hh : 50 ≤ d+a) :
    rightEffort p (pt r) (pt d+pt a-0.05) ≤ pt (rightCost r d a) := by
  have hs : shift d a ≤ d+a-50 := by
    unfold shift
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  rw [←Calc.sum_val,show (0.05:ℝ)=pt 50 by norm_num [pt],←Calc.delta_val hh]
  exact (Calc.RayCap.right_order hp hs).trans
    ((Calc.charge_upper hp hr (Nat.le_add_right _ _) (Calc.sum_val r (shift d a)).symm).trans
      (round_up _).le)

theorem average_bound (hp : p.σ=5) (hr : 0 < r) (hk : k ≤ q.k) (hk' : k < 160)
    (hh : 50 ≤ d+a) (hl : d+a ≤ 8000)
    (he : 250000*(q.k+1)+25+d^2 ≤ (d+a)^2) (next : Bool) :
    Saving.Aupper p (pt r) (floorV k+0.01)
      (savedCeil next (floorV k+0.01) (pt d) (costs (floorV k+0.01) (pt d))) ≤
    0.08*(pt a+0.01)*pt (leftRate r) + 0.20*pt (rightCost r d a) := by
  have hh' := Nat.cast_le (α:=ℝ) |>.mpr hh
  have hl' := Nat.cast_le (α:=ℝ) |>.mpr hl
  have he' := Nat.cast_le (α:=ℝ) |>.mpr he
  have hv := Nat.cast_le (α:=ℝ) |>.mpr hk
  have hv' := Nat.cast_le (α:=ℝ) |>.mpr (show k ≤ 159 by omega)
  push_cast at hh' hl' he' hv'
  have h₁ : pt d+pt a ≤ 8 := by unfold pt;linarith only [hl']
  have h₂ : 0.05 ≤ pt d+pt a := by unfold pt;linarith only [hh']
  have h₃ : floorV k+0.01 ≤ 1.60 := by unfold floorV;linarith only [hv']
  have h₄ : floorV k+0.01+0.000001 ≤ price (pt d) (pt a) := by
    unfold price pt floorV
    linarith only [he',hv]
  have h₅ : pt a ≤ 8 := by linarith only [h₁,show 0 ≤ pt d by unfold pt;positivity]
  exact (average hp (by unfold pt;positivity) h₅ h₁ h₂ h₃ h₄ next (pt r)).trans
    (add_le_add
      (mul_le_mul_of_nonneg_left (rate_left hp hr) (by unfold pt;positivity))
      (mul_le_mul_of_nonneg_left (tail_price hp hr hh) (by norm_num)))

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid

end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
set_option maxHeartbeats 8500000
set_option maxRecDepth 26000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k r d a : ℕ} {next : Bool}
variable {m L β ξ c y w : ℝ}

theorem reject (hp : p.σ=5) (hq : Good q) (hh : Hit q next s i j k a) :
    ¬Necessary p next s i j k m L β ξ c y w := by
  intro hn
  obtain ⟨hm,hg,hij,hi,hk,hk',hl,hu,hpr,hfi⟩ := hh
  obtain ⟨_,hi',_,_,hj',hk₀⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    apply le_trans _ (FineGate.Force.span_lower hi' hj')
    linarith only [hx]
  have h₁ : 3.5 ≤ gapFloor i j := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx,hg']
  have h₂ : gapFloor i j ≤ 10.4 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    have hy : 0 ≤ slopeEdge j := by unfold slopeEdge Saving.Near.rate;split <;> norm_num
    have hz := mul_nonneg hy (show 0 ≤ node j+0.025 by unfold node;positivity)
    unfold gapFloor
    have hi'' : node i ≤ 10.4 := by unfold node;linarith only [hx]
    linarith only [hz,hi'']
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₄ : floorV k+0.01 ≤ 1.6 := by
    have hx : (k:ℝ) ≤ 159 := by exact_mod_cast (show k≤159 by omega)
    unfold floorV
    linarith only [hx]
  have h₅ : next → floorV k+0.01 ≤ 0.35 := by
    intro he
    have hx : (k:ℝ) ≤ 34 := by exact_mod_cast (show k≤34 from Nat.le_of_lt_succ (hk' he))
    unfold floorV
    linarith only [hx]
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = pt (width i j) := by
    unfold floorD node pt width
    rw [Nat.cast_mul,Nat.cast_sub hij]
    push_cast
    ring
  have hr : centerLo s+node j=pt (radius s j) := by
    unfold centerLo node pt radius
    push_cast
    ring
  have hr' : centerHi s+(node j+0.025)=pt (radius s j+275) := by
    unfold centerHi centerLo node pt radius
    push_cast
    ring
  obtain ⟨ht₁,ht₂,hb₁,hb₂,hb₃⟩ := allowed hq
  obtain ⟨H,W,hh₁,hh₂,hpay⟩ := paid hq hg' h₃
  have hlim := (hn.saving hd₁ hd₂ h₅ _ (valid next h₄ _ _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hd,hr,hr'] at hlim
  have hav := average_bound (p:=p) (r:=radius s j) (d:=width i j) (a:=a) hp
    (by unfold radius;omega) hk hk₀ hl hu hpr next
  have hh := mul_le_mul_of_nonneg_left (rate_right hp (radius s j))
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  unfold Calc.rate at hh
  linarith only [hlim,hav,hh,hpay,scalar hfi]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid

open Wits.Gaussian.V14.Geo.OuterTrial.Gain
end
end
