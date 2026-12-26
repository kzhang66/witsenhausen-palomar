/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP47Roof

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackWide
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 27000000
set_option maxRecDepth 52000
set_option Elab.async false
variable {p : Parameters} {l A q L v m n : ℕ} {R S T U : F}

/- Reuse the four-slab estimate at a clipped last breakpoint, including
the short rows with Q < 3. The fourth term can only enlarge the sum. -/
theorem four_masses (p : Parameters) (A L : ℝ) {Q y : ℝ}
    (hQ : Q ∈ Icc (1.5:ℝ) 5.75) (hy : 1.5 ≤ y) :
    envelope p A Q L y ≤ firstMass p A Q L * bell y +
      secondMass p A Q * bell (y-0.30) +
      (tail p (A+1.5) / tail p (A+Q)) * bell (y-0.60) +
      (tail p (A+min 3 Q) / tail p (A+Q)) * bell (y-0.20*Q) := by
  have hq : Q ∈ Icc (0:ℝ) 5.75 := ⟨by linarith only [hQ.1],hQ.2⟩
  let g (i : ℕ) := tail p (A+joint Q i)
  let f (i : ℕ) := (g i-g (i+1))*bell (y-0.20*joint Q (i+1))
  have segment (s n : ℕ) (x : ℝ) (hx : x ≤ y)
      (hd : ∀ i < n, 0.20*joint Q (s+i+1) ≤ x) :
      ∑ i ∈ Finset.range n, f (s+i) ≤ g s * bell (y-x) := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, (g (s+i)-g (s+i+1))*bell (y-x) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left
        · exact bell_order (sub_nonneg.mpr hx)
            (sub_le_sub_left (hd i (Finset.mem_range.mp hi)) y)
        exact sub_nonneg.mpr (tail_antitone p (add_le_add le_rfl (joint_le hq (s+i)).2))
      _ = (g s-g (s+n))*bell (y-x) := by
        rw [←Finset.sum_mul]
        have he := Finset.sum_range_sub' (fun i => g (s+i)) n
        simp only [Nat.add_zero, ← Nat.add_assoc] at he
        rw [he]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_self _ (tpos p _).le) (positive_bell _).le
  have clipped (s i : ℕ) :
      0.20 * joint Q (s+i+1) ≤ 0.20 * (((s:ℝ)+i+1)/4) := by
    unfold joint
    push_cast
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have h₁ := segment 0 6 0.30 (by linarith only [hy]) (by
    intro i hi
    have h : (i:ℝ) ≤ 5 := by exact_mod_cast (show i ≤ 5 by omega)
    apply (clipped 0 i).trans
    push_cast
    linarith only [h])
  have h₂ := segment 6 6 0.60 (by linarith only [hy]) (by
    intro i hi
    have h : (i:ℝ) ≤ 5 := by exact_mod_cast (show i ≤ 5 by omega)
    apply (clipped 6 i).trans
    push_cast
    linarith only [h])
  have h₃ := segment 12 11 (0.20*Q) (by linarith only [hy,hQ.2]) (by
    intro i _
    exact mul_le_mul_of_nonneg_left (joint_le hq _).1.2 (by norm_num))
  have g₀ : g 0 = tail p A := by simp [g,joint,min_eq_left hq.1]
  have g₆ : g 6 = tail p (A+1.5) := by
    have h : joint Q 6 = 1.5 := by
      unfold joint
      rw [min_eq_left (by push_cast;linarith only [hQ.1])]
      norm_num
    simp only [g,h]
  have g₁₂ : g 12 = tail p (A+min 3 Q) := by
    norm_num [g,joint]
  simp only [Nat.zero_add,g₀] at h₁
  rw [g₆] at h₂
  rw [g₁₂] at h₃
  have hh : ∑ i ∈ Finset.range 23, f i ≤ tail p A * bell (y-0.30) +
      tail p (A+1.5)*bell (y-0.60) + tail p (A+min 3 Q)*bell (y-0.20*Q) := by
    rw [show 23 = 12+11 by decide,Finset.sum_range_add,show 12 = 6+6 by decide,
      Finset.sum_range_add]
    exact add_le_add (add_le_add h₁ h₂) h₃
  unfold envelope firstMass secondMass
  simp only [div_mul_eq_mul_div,←add_div]
  apply div_le_div_of_nonneg_right _ (tpos p _).le
  rw [add_assoc,add_assoc]
  rw [add_assoc] at hh
  exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ (tpos p _).le)
    (positive_bell _).le) hh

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
    (hQ : Q ∈ Icc (1.5:ℝ) 5.75) (hl : 0 ≤ L) (hm : m ≤ n) (hn : n ≤ 1650)
    (hv : 1 ≤ v-obs m) (hd : 1 ≤ obs n-0.20*Q) (he : 1 ≤ obs n-0.60) :
    obsTable 0.46 v (envelope p A Q L) (coverB v) ≤
      (∑ i ∈ Finset.range (n-m), 0.01*obsCap 0.46 v (envelope p A Q L (obs (m+i)))
        (coverB v (obs (m+i))) (obs (m+i))) +
      (v+0.46)^2 * (capTail (v-obs m) + firstMass p A Q L * capTail (obs n) +
        secondMass p A Q * capTail (obs n-0.30) +
        (tail p (A+1.5)/tail p (A+Q)) * capTail (obs n-0.60) +
        (tail p (A+min 3 Q)/tail p (A+Q)) * capTail (obs n-0.20*Q)) +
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
  have h₂ := late_sum (show 1 ≤ obs n-0.60 from he) 1650
  have h₃ := late_sum hd 1650
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (early_sum (hm.trans hn) hv)
    (mul_le_mul_of_nonneg_left h₀ hr)) (mul_le_mul_of_nonneg_left h₁ hs))
    (mul_le_mul_of_nonneg_left h₂ (ht (A+1.5)))) (mul_le_mul_of_nonneg_left h₃ (ht (A+min 3 Q)))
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

def finePrice (v y P B : Nat) :=
  let w := if 3300 ≤ y ∧ 710*(P+B) ≤ v*B then v else v+460
  w*w*P*B/(P+B)+1

def fineTerm (r s t u d v i : Nat) :=
  let y := tick i
  finePrice v y (fineP r s t u d y) (1000000 * db (sepB v y))

def fineSum (R S T U : F) (d v m n : Nat) :=
  sumN (fun j => fineTerm (units R) (units S) (units T) (units U) d v (m+j)) (n-m)

def fineTable (A q L v m n : Nat) : F :=
  let R := g 1001*ratio (A-L) (A+q)
  let S := ratio A (A+q)
  let T := ratio (A+1500) (A+q)
  let U := ratio (A+min 3000 q) (A+q)
  frac (fineSum R S T U (q/5) v m n) (100000000*denom) +
    gateTails R S T U (q/5) v m n + side (v-1500) + side (18000-v)

theorem drop_bound {x y p b r s : ℝ}
    (hx : 6 ≤ x) (hy : 3.3 ≤ y)
    (hp : 0 < p) (hb : 0 < b)
    (hr : p ≤ r) (hs : b ≤ s) (ht : 0.71*(r+s) ≤ x*s) :
    obsCap 0.46 x p b y ≤ x^2 * harm r s := by
  have hm := Charge.harmonic_mono hp.le hb.le hr hs
  have hr' := hp.trans_le hr
  have hs' := hb.trans_le hs
  have hx' : 0 < x := by linarith
  unfold obsCap
  split
  · exact mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  next h =>
    have hy' : 2/y ≤ 0.61 := by rw [div_le_iff₀ (by linarith : 0 < y)];linarith
    rw [max_eq_right hy'] at h
    have ht' : x*harm p b ≤ 0.61*r := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 0.61))
      convert mul_le_mul_of_nonneg_right (not_lt.mp h) hp.le using 1
      unfold harm
      ring
    have hu : 0.71*r ≤ x*harm r s := by
      rw [harm,←mul_div_assoc,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left ht hr'.le]
    have he : 0.61*(x+0.46)^2 ≤ 0.71*x^2 := by
      nlinarith only [hx,sq_nonneg (x-6)]
    apply le_of_mul_le_mul_left _ hx'
    calc
      _ = (x+0.46)^2 * (x * harm p b) := by ring
      _ ≤ (x+0.46)^2 * (0.61*r) := mul_le_mul_of_nonneg_left ht' (sq_nonneg _)
      _ ≤ x^2 * (0.71*r) := by linarith only [mul_le_mul_of_nonneg_right he hr'.le]
      _ ≤ x^2 * (x * harm r s) := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = _ := by ring

theorem price_val {P B v y : ℕ} {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b)
    (hr : p ≤ readD P) (hs : b ≤ readD B) (hv : 6000 ≤ v) :
    0.01 * obsCap 0.46 (pt v) p b (pt y) ≤
      (finePrice v y P B : ℝ)/(100000000*(denom:ℝ)) := by
  let w := if 3300 ≤ y ∧ 710*(P+B) ≤ v*B then v else v+460
  have hv' : 6 ≤ pt v := by
    unfold pt
    have h : (6000:ℝ) ≤ v := by exact_mod_cast hv
    linarith
  have hd := dpos
  have h₁ : obsCap 0.46 (pt v) p b (pt y) ≤ (pt w)^2 * harm (readD P) (readD B) := by
    unfold w
    split
    next h =>
      apply drop_bound hv' _ hp hb hr hs
      · have h₂ : (710:ℝ)*(P+B) ≤ (v:ℝ)*B := by exact_mod_cast h.2
        unfold readD pt
        rw [←add_div,←mul_div_assoc,←mul_div_assoc,div_le_div_iff_of_pos_right hd]
        linarith only [h₂]
      have h₃ : (3300:ℝ) ≤ y := by exact_mod_cast h.1
      unfold pt
      linarith
    unfold obsCap
    rw [sum_val,show pt 460=0.46 by norm_num [pt]]
    have hh := Charge.harmonic_mono hp.le hb.le hr hs
    split
    · exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) hh
        (sum_harm hp hb.le).1 (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  have hP : 0 < (P:ℝ) := by
    have hh := hp.trans_le hr
    rw [readD,lt_div_iff₀ hd,zero_mul] at hh
    exact hh
  have hPB : 0 < P+B := Nat.add_pos_left (by exact_mod_cast hP) B
  have ht : (w:ℝ)*w*P*B ≤ ((P:ℝ)+B)*(finePrice v y P B:ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ (w*w*P*B) hPB).le
  apply le_trans (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 0.01))
  rw [harm,readD,readD,←add_div]
  have he : (P:ℝ)/denom * ((B:ℝ)/denom) / (((P:ℝ)+B)/denom) =
      (P:ℝ)*B/((P:ℝ)+B)/denom := by
    field_simp [hd.ne']
  rw [he,←mul_div_assoc,←mul_div_assoc,←div_div,div_le_div_iff_of_pos_right hd]
  rw [pt,div_pow,div_mul_div_comm,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [ht]

theorem read_mix (hq : pt q ∈ Icc (1.5:ℝ) 5.75)
    (hd : pt (q/5) = 0.20*pt q)
    (hr : firstMass p (pt A) (pt q) (pt L) ≤ R.val)
    (hs : secondMass p (pt A) (pt q) ≤ S.val)
    (ht : tail p (pt A+1.5)/tail p (pt A+pt q) ≤ T.val)
    (hu : tail p (pt A+min 3 (pt q))/tail p (pt A+pt q) ≤ U.val) (i : ℕ) :
    envelope p (pt A) (pt q) (pt L) (obs i) ≤
      readD (fineP (units R) (units S) (units T) (units U) (q/5) (tick i)) := by
  have hi : q/5 ≤ tick i := by
    have hx : pt (q/5) ≤ pt (tick i) := by
      rw [hd,tick_value];linarith only [hq.2,obs_lo i]
    rw [pt,pt,div_le_div_iff_of_pos_right (by norm_num)] at hx
    exact_mod_cast hx
  have h₀ : 1500 ≤ tick i := by unfold tick;omega
  apply (four_masses p _ _ hq (obs_lo i)).trans
  simp only [fineP,read_sum]
  have hh := add_le_add (add_le_add (add_le_add (point_charge hr (tick i))
    (point_charge hs (tick i-300))) (point_charge ht (tick i-600))) (point_charge hu (tick i-q/5))
  rw [delta_val (show 300 ≤ tick i by omega),delta_val (show 600 ≤ tick i by omega),
    delta_val hi,hd,tick_value,show pt 300=0.30 by norm_num [pt],
    show pt 600=0.60 by norm_num [pt]] at hh
  exact hh

def Window (A q v m n : ℕ) : Prop :=
  (0 < loE (jump (A+1500) (A+q)+1) ∧ 0 < loE (jump (A+min 3000 q) (A+q)+1)) ∧
  (1500 ≤ q ∧ 6000 ≤ v ∧ m ≤ n ∧ n ≤ 1650 ∧ tick n ≥ max 1600 (1000+q/5) ∧ v ≥ 1000+tick m)

instance (A q v m n : ℕ) : Decidable (Window A q v m n) := by
  unfold Window; infer_instance

-- Reuse the pointwise upper estimates with the independent hypotheses.

theorem window_sum (hc : Guarded l A q L v) (hf : Window A q v m n)
    (R S T U : F)
    (hr : firstMass p (pt A) (pt q) (pt L) ≤ R.val)
    (hs : secondMass p (pt A) (pt q) ≤ S.val)
    (ht : tail p (pt A+1.5)/tail p (pt A+pt q) ≤ T.val)
    (hu : tail p (pt A+min 3 (pt q))/tail p (pt A+pt q) ≤ U.val) :
    (∑ i ∈ Finset.range (n-m), 0.01*obsCap 0.46 (pt v)
      (envelope p (pt A) (pt q) (pt L) (obs (m+i)))
      (coverB (pt v) (obs (m+i))) (obs (m+i))) ≤
      (frac (fineSum R S T U (q/5) v m n) (100000000*denom)).val := by
  have hd := grid_of_guarded hc
  obtain ⟨_,_,⟨_,_,_,hq,_⟩⟩ := hc
  obtain ⟨_,hl,hv,_⟩ := hf
  have hq' : pt q ∈ Icc (1.5:ℝ) 5.75 := by
    have h₁ : (1500:ℝ) ≤ q := by exact_mod_cast hl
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
  have hU := ratio_bound hp (show 0<A+min 3000 q by omega) (show A+min 3000 q ≤ A+q by omega) hu
  rw [sum_val,sum_val,show pt 1500=1.5 by norm_num [pt]] at hT
  rw [sum_val,sum_val,show pt (min 3000 q)=min 3 (pt q) by rw [pt,Nat.cast_min, ← min_div_div_right (by norm_num : (0:ℝ) ≤ 1000)];norm_num [pt]] at hU
  have hmid := bound _ _ _ _ hR hS hT hU
  have htails := BackTail.gate_tails_val hR hS hT hU (show tick m < v by omega)
    (show q/5 < tick n by omega)
  rw [hq5] at htails
  have hQ : pt q ∈ Icc (1.5:ℝ) 5.75 := by
    have hx : (q:ℝ) ≤ 5750 := by exact_mod_cast hqu
    have hy : (1500:ℝ) ≤ q := by exact_mod_cast hql
    unfold pt
    constructor <;> linarith only [hx,hy]
  have hev : 1 ≤ pt v - obs m := by
    have hx : (1000:ℝ)+(tick m:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
    rw [←tick_value]
    unfold pt
    linarith only [hx]
  have hed : 1 ≤ obs n - 0.20*pt q := by
    have hx : (1000:ℝ)+((q/5:ℕ):ℝ) ≤ (tick n:ℝ) := by exact_mod_cast (show 1000+q/5 ≤ tick n by omega)
    rw [←hq5,←tick_value]
    unfold pt
    linarith only [hx]
  apply (gate_bill p hQ (show 0 ≤ pt L by unfold pt;positivity) hm hn hev hed (by
    have hx : (1600:ℝ) ≤ tick n := by exact_mod_cast (show 1600 ≤ tick n by omega)
    rw [←tick_value]
    unfold pt
    linarith only [hx])).trans
  have hleft := side_price (show 0<v-1500 by omega)
  have hright := side_price (show 0<18000-v by omega)
  rw [delta_val (show 1500 ≤ v by omega),show pt 1500=1.5 by norm_num [pt]] at hleft
  rw [delta_val hvu.le,show pt 18000=18 by norm_num [pt]] at hright
  simp only [fineTable,val_plus]
  exact add_le_add (add_le_add (add_le_add hmid htails) hleft) hright


variable {ξ c : ℝ}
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
    (BackTail.radius_bound _ _ _ _ _ _ _ hr hv' (by unfold pt;positivity) hq) (by norm_num)).trans ?_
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


end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackWide
