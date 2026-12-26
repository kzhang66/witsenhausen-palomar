/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP94Depot031
public import WitsBenchmark.BP_V14CP94Depot033_M

@[expose] public section

/- V14NewAtlasAfterQ4422Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4422
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_649_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4422
end

/- V14NewAtlasAfterQ4422 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_650_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def afterQ4422 : Quote := ⟨44,22,33,1106804644422573056,200254433320448643,691,337,69,61097845530141564928⟩
theorem afterQ4422_ok : Good afterQ4422 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_650_use_entries (q:=afterQ4422) (h:=645) (by decide +kernel) Acc.AfterQ4422.trialOK_here Acc.AfterQ4422.pricing⟩



end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewAtlasAfterQ4424Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4424
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_656_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.AfterQ4424
end

/- V14NewAtlasAfterQ4424 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_657_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def afterQ4424 : Quote := ⟨44,24,29,1337388945343942400,219754534217085934,686,349,68,82473464912770514944⟩
theorem afterQ4424_ok : Good afterQ4424 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_657_use_entries (q:=afterQ4424) (h:=640) (by decide +kernel) Acc.AfterQ4424.trialOK_here Acc.AfterQ4424.pricing⟩



end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewAtlasNextFare -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare.After
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc
set_option maxHeartbeats 18000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {d k j u : ℕ} {b : Plan}

def index (u j : ℕ) := min 97 (j-(6*u+24)/25)

theorem index_le (u j : ℕ) : step (index u j) ≤ angle ((u:ℝ)/40) (step j) := by
  have h₁ : (index u j:ℝ) ≤ 97 := by exact_mod_cast (show index u j ≤ 97 by unfold index;omega)
  apply le_min
  · unfold step
    linarith only [h₁]
  by_cases he : index u j = 0
  · rw [he,step,Nat.cast_zero,zero_div]
    exact le_max_right _ _
  have h₂ : 25*(index u j:ℝ)+6*u ≤ 25*j := by
    exact_mod_cast (show 25*index u j+6*u ≤ 25*j by unfold index at *;omega)
  apply le_trans _ (le_max_left _ _)
  unfold step
  linarith only [h₂]

def bid (b : Plan) (u j : ℕ) :=
  cosLo (index u j)*(10^7*(35-b.K)+2400*u*u)/10^15+4000*j*(5*b.L+j)-2400*u*u

def fee (b : Plan) (u j : ℕ) :=
  if j < 194 then max (bill b j) (bid b u j) else bill b j

def book (b : Plan) (u j : ℕ) : ℤ := fee b u j

theorem rebate (hK : b.K ≤ 27) {B : ℕ} (hf : B ≤ bid b u j)
    (he : 0 < B) :
    (B:ℝ)/10^9 ≤ Saving.second ((b.K:ℝ)/100) ((u:ℝ)/40) (step j) -
       (b.K:ℝ)/100+0.04*step j*(2*((b.L:ℝ)/40)+step j) := by
  have hx : index u j < 194 := by unfold index;omega
  have hc := (local_wave hx (true_angles ⟨index u j,hx⟩)).1
  have ha := index_le u j
  have hcos := cos_monotone (show 0 ≤ step (index u j) by unfold step;positivity)
    (by linarith only [(angle_limits ((u:ℝ)/40) (step j)).2,reach_bounds.2]) ha
  have hh : (cosLo (index u j):ℝ)/10^15 ≤
      1-Real.cos (freq*angle ((u:ℝ)/40) (step j)) := hc.trans (sub_le_sub_left hcos _)
  have hu := mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤
      10^7*((35-b.K:ℕ):ℝ)+2400*u*u by positivity)
  have h := Nat.div_mul_le_self (cosLo (index u j)*(10^7*(35-b.K)+2400*u*u)) (10^15)
  have hn : (B+2400*u*u)*10^15 ≤
      cosLo (index u j)*(10^7*(35-b.K)+2400*u*u)+4000*j*(5*b.L+j)*10^15 := by
    have hf' : B+2400*u*u ≤
        cosLo (index u j)*(10^7*(35-b.K)+2400*u*u)/10^15+4000*j*(5*b.L+j) := by
      unfold bid at hf
      omega
    exact (Nat.mul_le_mul_right _ hf').trans (by rw [Nat.add_mul]; exact Nat.add_le_add_right h _)
  have hv := Nat.cast_le (α:=ℝ) |>.mpr hn
  rw [Nat.cast_sub (show b.K ≤ 35 by omega)] at hu
  push_cast at hu hv
  rw [Nat.cast_sub (show b.K ≤ 35 by omega)] at hv
  push_cast at hv
  unfold Saving.second
  unfold step at hu ⊢
  linarith only [hv,hu]

theorem admissible (hd : b.L ≤ d) (hk : k < b.K) (hK : b.K ≤ 27)
    (hu : d+1 ≤ u) :
    ∀ j < 800, ∃ t > 0, (book b u j:ℝ)/10^9 ≤
      entryFloor true (((k:ℝ)+1)/100) ((d:ℝ)/40) (((d:ℝ)/40)+0.025) t j := by
  intro j hj
  obtain ⟨t,ht,h⟩ := ready (next:=true) hd hk hK (((d:ℝ)/40)+0.025) j hj
  refine ⟨t,ht,?_⟩
  by_cases hb : fee b u j ≤ bill b j
  · exact le_trans (div_le_div_of_nonneg_right (by simpa only [book,ledger,Int.cast_natCast,Nat.cast_le] using hb)
      (by norm_num : (0:ℝ) ≤ 10^9)) h
  have hm : j < 194 := by unfold fee at hb;split at hb <;> omega
  have hx : fee b u j ≤ bid b u j := by unfold fee at *;rw [if_pos hm] at *;omega
  have hh := rebate hK hx (by omega)
  have hv := second_grid
    (show ((k:ℝ)+1)/100 ≤ (b.K:ℝ)/100 from div_le_div_of_nonneg_right
      (by exact_mod_cast hk) (by norm_num))
    (show (b.K:ℝ)/100 ≤ 0.35 by
      have hK' : (b.K:ℝ) ≤ 27 := by exact_mod_cast hK
      linarith only [hK'])
    (show 0 ≤ (d:ℝ)/40+0.025 by positivity)
    (show (d:ℝ)/40+0.025 ≤ (u:ℝ)/40 by
      have hu' : (d:ℝ)+1 ≤ u := by exact_mod_cast hu
      linarith only [hu']) (le_refl (step j))
  have hL := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hd)
    (show 0 ≤ step j by unfold step;positivity)
  rw [entryFloor,if_pos rfl]
  apply le_max_of_le_right
  rw [better,if_pos hm,book,Int.cast_natCast]
  linarith only [hh,hv,hL]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare.After
end
end

/- V14NewAtlasAfterWing -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare.After
open Parameters Local Local.Low TableBound Trace Packet Central Saving Calc
set_option maxHeartbeats 32000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {d i j k n c : ℕ} {x V r u v : ℝ}
variable {U : ℕ} {b : Plan} {xs : Strip}

def Paid (b : Plan) (U : ℕ) (xs : Strip) :=
  ∀ j : Fin 800, pay xs ((j.val+1)*40000) (fee b U j) = true

instance (b : Plan) (U : ℕ) (xs : Strip) : Decidable (Paid b U xs) := by unfold Paid;infer_instance

theorem paid_bound (h : Paid b U xs) (hj : j < 800) (i : ℕ) :
    (Saving.score (book b U) i j:ℝ)/10^9 ≤ wing xs (Saving.knot i)/10^9 := by
  have hb := pay_sound (h ⟨j,hj⟩) (Saving.knot i)
  dsimp only [Fin.val_mk] at hb
  unfold Saving.score book
  push_cast at hb ⊢
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold Saving.knot at hb ⊢
  linarith only [hb]

theorem cap_after (h : Paid b U xs) (ht : Tail b xs) (hi : i ≤ 320)
    (hv : V ≤ (b.K:ℝ)/100) (hd : b.L ≤ d) :
    savedCeil true V ((d:ℝ)/40) (book b U) i ≤ wing xs (Saving.knot i)/10^9 := by
  have hh : (winningScore (book b U) i:ℝ)/10^9 ≤ wing xs (Saving.knot i)/10^9 := by
    rw [winningScore,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
    exact max_le (div_nonneg (wing_nonneg _ _) (by positivity))
      (paid_bound h (Nat.lt_succ_of_le (exact_integer (book b U) hi).1.2.1) _)
  have he := max_le hh (tail_le ht hi hv hd)
  unfold savedCeil
  dsimp only
  split
  · exact (min_le_left _ _).trans he
  exact he

theorem hats_after (hp : p.σ=5) (h : Paid b U xs) (ht : Tail b xs) (hd : b.L ≤ d)
    (hv : V ≤ (b.K:ℝ)/100) (r : ℝ) (hi : i ≤ 320) :
    Saving.hats p r (savedCeil true V ((d:ℝ)/40) (book b U)) i +
      (∫ x in Ioi (r+Saving.knot i), envelope xs (x-r) ∂p.source) ≤
        ∫ x in Ioi r, envelope xs (x-r) ∂p.source := by
  induction i with
  | zero => simp [Saving.hats,Saving.knot]
  | succ i ih =>
    have hh := total_int p r xs
    have hl := Second.rise i
    have hu := ih (by omega)
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil true V ((d:ℝ)/40) (book b U) i)
      (savedCeil true V ((d:ℝ)/40) (book b U) (i+1)) hl.le
    rw [Saving.split_tail hh (show r+Saving.knot i ≤ r+Saving.knot (i+1) by linarith only [hl])] at hu
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) hu
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    apply le_trans (interpolate (by linarith only [hx.1]) (by linarith only [hx.2])
      (cap_after h ht (by omega) hv hd) (cap_after h ht hi hv hd))
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))

theorem average_after (hp : p.σ=5) (h : Paid b U xs) (ht : Tail b xs) (hd : b.L ≤ d)
    (hv : V ≤ (b.K:ℝ)/100) (hK : b.K ≤ 27) (r : ℝ) :
    Saving.Aupper p r V (savedCeil true V ((d:ℝ)/40) (book b U)) ≤
      (∫ x in Ioi r, wing xs (x-r) ∂p.source)/tail p r/10^9+0.7*rightEffort p r 12 := by
  have hh := hats_after hp h ht hd hv r (le_refl 320)
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  obtain ⟨hi,he⟩ := after_integral hp r V
  have hz : after p r V ≤ ∫ x in Ioi (r+16), envelope xs (x-r) ∂p.source := by
    rw [←he]
    apply setIntegral_mono_on hi.integrableOn (total_int p r xs).integrableOn measurableSet_Ioi
    intro x hx
    have hk : (b.K:ℝ) ≤ 27 := by exact_mod_cast hK
    exact tail_point xs (by linarith only [hv,hk])
      (by linarith only [mem_Ioi.mp hx])
  apply (div_le_div_of_nonneg_right ((add_le_add le_rfl hz).trans hh) (tpos p r).le).trans_eq
  unfold envelope
  rw [integral_add ((integrable p r xs).div_const _).integrableOn
      ((right_integrable p r 12).const_mul _).integrableOn,
    integral_div,integral_const_mul,add_div,mul_div_assoc (0.7:ℝ),
    Second.Risk27.effort hp r (by norm_num : (0:ℝ) ≤ 12)]
  ring

theorem payment_after (hp : p.σ=5) (h : Paid b U xs) (ht : Tail b xs) (hd : b.L ≤ d)
    (hv : V ≤ (b.K:ℝ)/100) (hK : b.K ≤ 27) (hi : 0 < i) (hr : pt i ≤ r) :
    Saving.Aupper p r V (savedCeil true V ((d:ℝ)/40) (book b U)) ≤
      (tab i xs:ℝ)/10^20 := by
  have h₁ := (wing_order hp hr xs).trans (total_le hp hi xs)
  have he : pt i + 12 = pt (i+12000) := by unfold pt;push_cast;ring
  have h₂ := (Rapid.price_order hp hr (by norm_num : (0:ℝ) ≤ 12) le_rfl).trans
    ((Calc.charge_upper hp hi (Nat.le_add_right i 12000) he).trans (rounded _))
  apply (average_after hp h ht hd hv hK r).trans
  unfold tab
  push_cast
  linarith only [h₁,h₂]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Fare.After
end
end

/- V14NewAtlasAfterRegion -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FareGrid.After
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price
open Calc (pt)
open Gain.Fare
set_option maxHeartbeats 24000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {q : Quote} {p : Parameters} {s i j k K r R d D u h C E : ℕ} {b : Fare.Plan} {xs : Fare.Strip}
variable {m L β ξ c y w : ℝ}


open Gain.Fare.After
private theorem p94_660_pt_mono {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)


def exactGap (i j : ℕ) := 50*i-(if j < 120 then 9 else 10)*(j+1)

theorem gap_equal (hi : 101 ≤ i) (hj : j ≤ 229) :
    (exactGap i j:ℝ)/2000 = gapFloor i j := by
  unfold exactGap gapFloor slopeEdge Saving.Near.rate node
  by_cases h : j < 120
  · have h' : (j:ℝ) ≤ 119 := by exact_mod_cast (show j ≤ 119 by omega)
    rw [if_pos h,if_pos (by linarith only [h'] : (j:ℝ)/40+0.025 ≤ 3),Nat.cast_sub (by omega)]
    push_cast
    ring
  have h' : (120:ℝ) ≤ j := by exact_mod_cast (show 120 ≤ j by omega)
  rw [if_neg h,if_neg (by linarith only [h'] : ¬(j:ℝ)/40+0.025 ≤ 3),Nat.cast_sub (by omega)]
  push_cast
  ring

theorem reject_after (hp : p.σ=5) (hb : Gain.Fare.After.Paid b (D+1) xs) (htail : Tail b xs) (hbK : b.K ≤ 27) (hq : Good q) (h : Region xs q K r R D)
    (hg : 200*q.m ≤ exactGap i j) (hij : j+2 ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R)
    (hlo : b.L ≤ i-j) (hhi : i-j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hpr : k < b.K) :
    ¬Necessary p true s i j k m L β ξ c y w := by
  intro hn
  obtain ⟨hm,hr₀,ht⟩ := h
  have hij' : j ≤ i := by omega
  obtain ⟨_,hi',_,_,hj',_⟩ := hn.indices
  have hg' : (q.m:ℝ)/10 ≤ gapFloor i j := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    push_cast at hx
    rw [←gap_equal hi' hj']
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
  have h₅ : true = true → floorV k+0.01 ≤ 0.35 := by
    have hkk : (k:ℝ) ≤ 26 := by exact_mod_cast (show k ≤ 26 by omega)
    unfold floorV
    intro _
    linarith only [hkk]
  have hd₁ : 0 ≤ floorD i j := by
    unfold floorD node
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij') (by norm_num))
  have hd₂ : floorD i j+0.025 ≤ 32 := by
    have hx : (i:ℝ) ≤ 416 := by exact_mod_cast hi
    unfold floorD node
    linarith only [hx,Nat.cast_nonneg (α:=ℝ) j]
  have hd : floorD i j = ((i-j:ℕ):ℝ)/40 := by
    unfold floorD node
    rw [Nat.cast_sub hij']
    ring
  have he : ((i-j:ℕ):ℝ)/40 = pt (width i j) := by
    unfold pt width
    push_cast
    ring
  have hf : floorV k+0.01 = ((k:ℝ)+1)/100 := by unfold floorV;ring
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
  have hs := hn.saving hd₁ hd₂ h₅
  rw [hd,hf] at hs
  rw [hf] at hh₂
  have hlim := (hs _ (admissible (b:=b) hlo hpr hbK (Nat.add_le_add_right hhi 1))).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hr,hr'] at hlim
  have hvk : ((k:ℝ)+1)/100 ≤ (b.K:ℝ)/100 := by
    have hi' : (k:ℝ)+1 ≤ b.K := by exact_mod_cast (show k+1 ≤ b.K by omega)
    exact div_le_div_of_nonneg_right hi' (by norm_num)
  have hav := payment_after hp hb htail hlo hvk hbK hr₀ (p94_660_pt_mono hr₁)
  rw [he] at hav hlim
  have hu := mean_order hp (p94_660_pt_mono (Nat.add_le_add_right hr₂ 275))
  have hs' := sub_le_sub_left (rate_right hp R) 0
  have hd₃ : pt (width i j) ≤ pt (25*D) := p94_660_pt_mono (Nat.mul_le_mul_left 25 hhi)
  have hm₁ : pt (width i j)+0.025-(Calc.rate p (pt (radius s j+275))-pt (radius s j+275)) ≤
      pt (25*D)+0.025-(pt (rightRate R)-pt (R+275)) := by
    linarith only [hd₃,hu,hs']
  have ho := mul_le_mul_of_nonneg_left hm₁
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (show floorV K ≤ floorV k from div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁) (by norm_num))
    (sub_nonneg.mpr hb₃)
  unfold Calc.rate at ho
  linarith only [hlim,hav,ho,hpay,hv,scalar ht]



def Clear (r R d D f F M : ℕ) : Prop :=
  ∀ {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ},
    p.σ=5 → j+2 ≤ i → i ≤ 416 → M ≤ exactGap i j → r ≤ radius s j → radius s j ≤ R →
    d ≤ i-j → i-j ≤ D → f ≤ k → k ≤ F → ¬Necessary p true s i j k m L β ξ c y w

variable {d f F M t : ℕ}

theorem cover (hb : Gain.Fare.After.Paid b (D+1) xs) (ht : Tail b xs) (hq : Good q)
    (h : Region xs q f r R D) (hn : 200*q.m ≤ M ∧ b.L ≤ d ∧ F ≤ q.k ∧ F < b.K ∧ b.K ≤ 27) :
    Clear r R d D f F M := by
  intro p s i j k m L β ξ c y w hp hj hi hm ha hR hd hD hf hF
  obtain ⟨he,hl,hk,hk',hK⟩ := hn
  exact reject_after hp hb ht hK hq h (he.trans hm) hj hi ha hR (hl.trans hd) hD hf
    (hF.trans hk) (hF.trans_lt hk')

theorem partition (t : ℕ) (hmod : t % 25 = 0) (ha : Clear r t d D f F M)
    (hb : Clear (t+25) R d D f F M) : Clear r R d D f F M := by
  intro p s i j k m L β ξ c y w hp hj hi hm hr hR hd hD hf hF hn
  by_cases h : radius s j ≤ t
  · exact ha hp hj hi hm hr h hd hD hf hF hn
  have ht : t+25 ≤ radius s j := by
    unfold radius at *
    omega
  exact hb hp hj hi hm ht hR hd hD hf hF hn

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid.FareGrid.After
end
end

/- V14NewAtlasMint4922Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4922
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_666_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4922
end

/- V14NewAtlasMint4923Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4923
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_672_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint4923
end

/- V14NewAtlasMint5022Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5022
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_678_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Mint5022
end
