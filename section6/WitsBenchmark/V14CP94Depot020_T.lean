/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14NewRapidHighCharge
public import WitsBenchmark.V14CP94Depot010
public import WitsBenchmark.BP_V14CP94Depot007_M

@[expose] public section

/- V14NewRapidHighBarrier -/
section
/-! Uniform pressure excludes the lower displacement cells. Each rectangle
uses the upper effort inequality and the lower pressure at its worst edges. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
open GateCount
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k z l u h K : ℕ} {m L β ξ c y w : ℝ} {next : Bool}

private theorem p94_341_shortTile (hc : RowCode s m L β ξ c)
    (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z) (hb : β ≤ 0.20)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hx : 8800+(h+1)*(h+1) ≤ 400*K+(l-h)*(l-h))
    (hr : K ≤ lowerRisk z l u h)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₁ : l-h ≤ base i j := by unfold base; omega
  have h₂ := Nat.mul_le_mul h₁ h₁
  have h₃ := Nat.add_le_add_right hj 1
  have h₄ := Nat.mul_le_mul h₃ h₃
  have h₅ := risk_max s j
  have hk : k < K := by omega
  exact coarse hc hm hz hl hi hu hj (Or.inl hb) hr hk (fromCell hn)


private theorem p94_341_cap_end {a : ℕ} (hi : a ≤ i) (hj : j ≤ h)
    (he : 8800+(h+1)^2 ≤ (a-h)^2)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  have hr := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₀ := risk_max s j
  have h₁ := Nat.pow_le_pow_left (show a-h ≤ base i j by unfold base;omega) 2
  have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right hj 1) 2
  simp only [pow_two] at h₁ h₂ he
  omega

theorem low48 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 48 ≤ j) (hh : j ≤ 65)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=48) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  by_cases h146 : i ≤ 146
  · exact p94_341_shortTile (l:=101) (u:=146) (K:=30) hc hm (by decide) hb
      (by decide) (by omega) h146 hh (by decide) (by decide +kernel) hn
  by_cases h210 : i ≤ 210
  · exact p94_341_shortTile (l:=147) (u:=210) (K:=17) hc hm (by decide) hb
      (by decide) (by omega) h210 hh (by decide) (by decide +kernel) hn
  exact p94_341_cap_end (a:=211) (by omega) hh (by decide) hn

theorem low101 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 101 ≤ j) (hh : j ≤ 106) (hd : j+5 ≤ i)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=66) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  by_cases h158 : i ≤ 158
  · exact p94_341_shortTile (l:=106) (u:=158) (K:=51) hc hm (by decide) hb
      (by decide) (by omega) h158 hh (by decide) (by decide +kernel) hn
  by_cases h213 : i ≤ 213
  · exact p94_341_shortTile (l:=159) (u:=213) (K:=44) hc hm (by decide) hb
      (by decide) (by omega) h213 hh (by decide) (by decide +kernel) hn
  by_cases h249 : i ≤ 249
  · exact p94_341_shortTile (l:=214) (u:=249) (K:=22) hc hm (by decide) hb
      (by decide) (by omega) h249 hh (by decide) (by decide +kernel) hn
  exact p94_341_cap_end (a:=250) (by omega) hh (by decide) hn

theorem low107 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 107 ≤ j) (hh : j ≤ 122) (hd : j+5 ≤ i)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=69) (n:=1) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  by_cases h163 : i ≤ 163
  · exact p94_341_shortTile (l:=112) (u:=163) (K:=60) hc hm (by decide) hb
      (by decide) (by omega) h163 hh (by decide) (by decide +kernel) hn
  by_cases h210 : i ≤ 210
  · exact p94_341_shortTile (l:=164) (u:=210) (K:=56) hc hm (by decide) hb
      (by decide) (by omega) h210 hh (by decide) (by decide +kernel) hn
  by_cases h234 : i ≤ 234
  · exact p94_341_shortTile (l:=211) (u:=234) (K:=41) hc hm (by decide) hb
      (by decide) (by omega) h234 hh (by decide) (by decide +kernel) hn
  by_cases h249 : i ≤ 249
  · exact p94_341_shortTile (l:=235) (u:=249) (K:=28) hc hm (by decide) hb
      (by decide) (by omega) h249 hh (by decide) (by decide +kernel) hn
  by_cases h261 : i ≤ 261
  · exact p94_341_shortTile (l:=250) (u:=261) (K:=19) hc hm (by decide) hb
      (by decide) (by omega) h261 hh (by decide) (by decide +kernel) hn
  by_cases h276 : i ≤ 276
  · exact p94_341_shortTile (l:=262) (u:=276) (K:=11) hc hm (by decide) hb
      (by decide) (by omega) h276 hh (by decide) (by decide +kernel) hn
  exact p94_341_cap_end (a:=277) (by omega) hh (by decide) hn

theorem low123 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 123 ≤ j) (hh : j ≤ 130) (hd : j+22 ≤ i)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=74) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  by_cases h201 : i ≤ 201
  · exact p94_341_shortTile (l:=145) (u:=201) (K:=65) hc hm (by decide) hb
      (by decide) (by omega) h201 hh (by decide) (by decide +kernel) hn
  by_cases h231 : i ≤ 231
  · exact p94_341_shortTile (l:=202) (u:=231) (K:=52) hc hm (by decide) hb
      (by decide) (by omega) h231 hh (by decide) (by decide +kernel) hn
  by_cases h246 : i ≤ 246
  · exact p94_341_shortTile (l:=232) (u:=246) (K:=39) hc hm (by decide) hb
      (by decide) (by omega) h246 hh (by decide) (by decide +kernel) hn
  by_cases h255 : i ≤ 255
  · exact p94_341_shortTile (l:=247) (u:=255) (K:=31) hc hm (by decide) hb
      (by decide) (by omega) h255 hh (by decide) (by decide +kernel) hn
  by_cases h261 : i ≤ 261
  · exact p94_341_shortTile (l:=256) (u:=261) (K:=26) hc hm (by decide) hb
      (by decide) (by omega) h261 hh (by decide) (by decide +kernel) hn
  by_cases h266 : i ≤ 266
  · exact p94_341_shortTile (l:=262) (u:=266) (K:=22) hc hm (by decide) hb
      (by decide) (by omega) h266 hh (by decide) (by decide +kernel) hn
  by_cases h271 : i ≤ 271
  · exact p94_341_shortTile (l:=267) (u:=271) (K:=18) hc hm (by decide) hb
      (by decide) (by omega) h271 hh (by decide) (by decide +kernel) hn
  by_cases h276 : i ≤ 276
  · exact p94_341_shortTile (l:=272) (u:=276) (K:=15) hc hm (by decide) hb
      (by decide) (by omega) h276 hh (by decide) (by decide +kernel) hn
  by_cases h283 : i ≤ 283
  · exact p94_341_shortTile (l:=277) (u:=283) (K:=11) hc hm (by decide) hb
      (by decide) (by omega) h283 hh (by decide) (by decide +kernel) hn
  by_cases h296 : i ≤ 296
  · exact p94_341_shortTile (l:=284) (u:=296) (K:=6) hc hm (by decide) hb
      (by decide) (by omega) h296 hh (by decide) (by decide +kernel) hn
  exact p94_341_cap_end (a:=297) (by omega) hh (by decide) hn

theorem low131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 132) (hd : j+22 ≤ i)
    (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨hb,hm⟩ := row_credit (w:=100) (q:=77) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  by_cases h208 : i ≤ 208
  · exact p94_341_shortTile (l:=153) (u:=208) (K:=66) hc hm (by decide) hb
      (by decide) (by omega) h208 hh (by decide) (by decide +kernel) hn
  by_cases h236 : i ≤ 236
  · exact p94_341_shortTile (l:=209) (u:=236) (K:=52) hc hm (by decide) hb
      (by decide) (by omega) h236 hh (by decide) (by decide +kernel) hn
  by_cases h250 : i ≤ 250
  · exact p94_341_shortTile (l:=237) (u:=250) (K:=39) hc hm (by decide) hb
      (by decide) (by omega) h250 hh (by decide) (by decide +kernel) hn
  by_cases h258 : i ≤ 258
  · exact p94_341_shortTile (l:=251) (u:=258) (K:=31) hc hm (by decide) hb
      (by decide) (by omega) h258 hh (by decide) (by decide +kernel) hn
  by_cases h264 : i ≤ 264
  · exact p94_341_shortTile (l:=259) (u:=264) (K:=26) hc hm (by decide) hb
      (by decide) (by omega) h264 hh (by decide) (by decide +kernel) hn
  by_cases h269 : i ≤ 269
  · exact p94_341_shortTile (l:=265) (u:=269) (K:=22) hc hm (by decide) hb
      (by decide) (by omega) h269 hh (by decide) (by decide +kernel) hn
  by_cases h273 : i ≤ 273
  · exact p94_341_shortTile (l:=270) (u:=273) (K:=19) hc hm (by decide) hb
      (by decide) (by omega) h273 hh (by decide) (by decide +kernel) hn
  by_cases h277 : i ≤ 277
  · exact p94_341_shortTile (l:=274) (u:=277) (K:=16) hc hm (by decide) hb
      (by decide) (by omega) h277 hh (by decide) (by decide +kernel) hn
  by_cases h282 : i ≤ 282
  · exact p94_341_shortTile (l:=278) (u:=282) (K:=13) hc hm (by decide) hb
      (by decide) (by omega) h282 hh (by decide) (by decide +kernel) hn
  by_cases h288 : i ≤ 288
  · exact p94_341_shortTile (l:=283) (u:=288) (K:=10) hc hm (by decide) hb
      (by decide) (by omega) h288 hh (by decide) (by decide +kernel) hn
  by_cases h303 : i ≤ 303
  · exact p94_341_shortTile (l:=289) (u:=303) (K:=5) hc hm (by decide) hb
      (by decide) (by omega) h303 hh (by decide) (by decide +kernel) hn
  exact p94_341_cap_end (a:=304) (by omega) hh (by decide) hn

theorem hundred_one (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hn : Necessary p next s i j k m L β ξ c y w) : 101 ≤ j := by
  have hj : 66 ≤ j := by
    by_contra! ht
    exact low48 hp hc hs hn.indices.2.2.2.1 (by omega) hn
  have hu := at_least_startJ hp hc (by omega) hj hn
  have he : startJ s=101 := by unfold startJ; split_ifs <;> omega
  rwa [he] at hu

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Tight
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved
end

/- V14NewRapidHighRawPlan -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

def Basic (l A q L v m : Nat) :=
  Checked l A q L v 9000 m m ∧
  source (l+q-25) (l+v-25) (A+q) (A+v+25) (l+q-25) (l+q-25+7100)
    (table A q L v (tick m) (tick m))
instance (l A q L v m : Nat) : Decidable (Basic l A q L v m) := by
  unfold Basic source
  infer_instance

def Early (s j : Nat) :=
  Basic (start s) (start s+250) (trialQ j) (length (start s+250)) (trialV s j 0) (middle s j)

instance (s j : Nat) : Decidable (Early s j) := by
  unfold Early
  infer_instance

def Raw (s : Nat) := Range (Early s) 101 123

theorem raw_at {s j : Nat} (h : Raw s) (a : 101 ≤ j) (b : j < 123) : Early s j :=
  h j a b

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighToll -/
section
/-! The fee for a set of neighboring negative displacements. A p94_343_quadratic
estimate keeps the two correlated linear factors in the same inequality. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 30000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {s i j k l u h B z t d g : ℕ}
variable {m L β ξ c y w : ℝ} {next : Bool}

private theorem p94_343_quadratic {X Y D G C U H N : ℝ} (hc : 0 ≤ C) (hu : 0 < U) (hn : 0 ≤ N)
    (hd : 0 ≤ D) (hg : 0 ≤ G) (hs : D+G ≤ X+Y) (hy : G ≤ Y)
    (h : H*(U+C) ≤ 625*N*C*(D+G)^2 ∨
      U*D ≤ C*G ∧ U*H ≤ 625*N*(U*D^2+C*G^2)) :
    U*H ≤ 625*N*(U*X^2+C*Y^2) := by
  rcases h with hh|⟨hh,hv⟩
  · have ha := pow_le_pow_left₀ (add_nonneg hd hg) hs 2
    have hb : H*(U+C) ≤ 625*N*C*(X+Y)^2 :=
      hh.trans (mul_le_mul_of_nonneg_left ha (by positivity))
    have hl := mul_le_mul_of_nonneg_left hb hu.le
    apply le_of_mul_le_mul_right _ (show 0 < U+C by positivity)
    linarith only [hl,mul_nonneg hn (sq_nonneg (U*X-C*Y))]
  apply hv.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_nonneg hu.le (sq_nonneg (X-D)),mul_nonneg hc (sq_nonneg (Y-G)),
    mul_nonneg (mul_nonneg hu.le hd) (sub_nonneg.mpr hs),
    mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hy)]

def cost (B t h : ℕ) := t^2+B*250000+625*(B-1)*(8800+(h+1)^2)
def amount (z B l u : ℕ) :=
  block (fun v => Prices.atom 1 B z (u+8) v) (80+Aligned.count (l+8))

def Enough (t z B l u h d g : ℕ) : Prop :=
  let H := cost B t h
  let C := amount z B l u
  0 < B ∧ d+g+2 ≤ 4*l ∧ g+h+1 ≤ 5*l ∧
  (H*(unit+C) ≤ 625*B*C*(d+g)^2 ∨ unit*d ≤ C*g ∧ unit*H ≤ 625*B*(unit*d^2+C*g^2))

instance (t z B l u h d g : ℕ) : Decidable (Enough t z B l u h d g) := by
  unfold Enough
  infer_instance

private theorem p94_343_transfer (hm : 0 < Sharp.trialM z) (hi : i ≤ u)
    (ht : 1.275-baseP i β ≤ edge t) :
    baseOdds (Sharp.trialM z) (baseP u β+0.05) (edge t) ≤
      baseOdds (Sharp.trialM z) (baseP i β+0.05) (edge t) := by
  have hd : baseP i β+0.05 ≤ baseP u β+0.05 := by
    have hv : (i:ℝ) ≤ u := by exact_mod_cast hi
    unfold baseP node
    linarith only [hv]
  have he : 0 ≤ edge t + (baseP i β+0.05) := by linarith only [ht]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hm.le
  linarith only [mul_nonneg (sub_nonneg.mpr hd) he,
    sq_nonneg ((baseP u β+0.05)-(baseP i β+0.05))]

private theorem p94_343_row_mono (hN : 0 < B) (hz : 0 < z) (hi : i ≤ u)
    (ht : 1.275-baseP i β ≤ edge t) :
    feeRect (Sharp.trialM z) (baseP u β+0.05) B t ≤
      feeRect (Sharp.trialM z) (baseP i β+0.05) B t := by
  have hm := Sharp.trialM_pos hz
  have he := p94_343_transfer hm hi ht
  have hp (v : ℕ) : 0 < baseOdds (Sharp.trialM z) (baseP v β+0.05) (edge t) :=
    mul_pos hm (exp_pos _)
  unfold feeRect
  dsimp only
  refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg ..)
  rw [div_le_div_iff₀ (by have := hp u; positivity) (by have := hp i; positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (B:ℝ))]

theorem start_point (hl : 101 ≤ l) (hi : l ≤ i) (hw : β=(8:ℝ)/40) :
    1.275-baseP i β ≤ edge (80+Aligned.count (l+8)) := by
  apply le_trans _ (Aligned.usable hl hw)
  have hv : (l:ℝ) ≤ i := by exact_mod_cast hi
  unfold baseP node
  linarith only [hv]

private theorem p94_343_tally (n : ℕ) (f : ℕ → ℕ) (r : ℕ → ℝ)
    (h : ∀ v < n, (B:ℝ)*val (f v) ≤ r v) :
    (B:ℝ)*val (block f n) ≤ ∑ v ∈ Finset.range n, r v := by
  induction n with
  | zero => simp [block,val]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add (ih (fun v hv => h v (by omega))) (h n (Nat.lt_succ_self _)))
    change (B:ℝ)*val (block f n + f n) ≤ _
    rw [val,val,val,Nat.cast_add,add_div,mul_add]

theorem amount_le (hN : 0 < B) (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u)
    (hw : β=(8:ℝ)/40) (hz : 0 < z) :
    (B:ℝ)*val (amount z B l u) ≤
      feeRows (Sharp.trialM z) β B i (Aligned.count (l+8)) := by
  apply p94_343_tally (80+Aligned.count (l+8)) (fun v => Prices.atom 1 B z (u+8) v)
    (fun v => feeRect (Sharp.trialM z) (baseP i β+0.05) B (0+v)/100)
  intro v hv
  rw [Nat.zero_add]
  have ht := (start_point hl hi hw).trans (edge_order _ _ hv.le)
  have hx := Prices.single (t:=v) (A:=1) (by decide) hN (by omega : 101 ≤ u) hw hz
  rw [Nat.cast_one,div_one,one_mul] at hx
  exact hx.trans (div_le_div_of_nonneg_right (p94_343_row_mono hN hz hu ht) (by norm_num))

private theorem p94_343_convert_price {r a v C U N K : ℝ} (hu : 0 < U)
    (h : U*(r^2+N*250000*(K+1)) ≤ 625*(U*(a^2+400*K)+N*v^2*C)) :
    0.04*(r/1000)^2 + N*((K+1)/100) ≤
      K/100+0.04*(a/40)^2 + (v/200)^2*(N*(C/U)) := by
  rw [←mul_div_assoc N C U,←mul_div_assoc _ (N*C) U,←sub_le_iff_le_add',le_div_iff₀ hu]
  linarith only [h]

theorem allowance (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (hw : β=(8:ℝ)/40) (hz : 0 < z) (ht : Enough t z B l u h d g)
    (hn : Necessary p next s i j k m L β ξ c y w) :
    0.04*(Calc.pt t)^2 + (B:ℝ)*(floorV k+0.01) ≤ minPrice i j k +
      (gapFloor i j)^2*feeRows (Sharp.trialM z) β B i (Aligned.count (l+8)) := by
  obtain ⟨hB,hs,hg,hq⟩ := ht
  have hs' : (d:ℝ)+g ≤ (base i j:ℝ)+spanGap i j := by
    exact_mod_cast (show d+g ≤ base i j+spanGap i j by unfold base spanGap; omega)
  have hg' : (g:ℝ) ≤ spanGap i j := by
    exact_mod_cast (show g ≤ spanGap i j by unfold spanGap; omega)
  have hw' := p94_343_quadratic (H:=(cost B t h:ℝ)) (Nat.cast_nonneg (amount z B l u))
    unit_pos (Nat.cast_nonneg B) (Nat.cast_nonneg d) (Nat.cast_nonneg g) hs' hg'
    (by exact_mod_cast hq)
  have he := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have h₁ := Nat.mul_le_mul (Nat.add_le_add_right hj 1) (Nat.add_le_add_right hj 1)
  have h₂ := risk_max s j
  have hh : 400*(k:ℝ)+(base i j:ℝ)^2 ≤ 8800+((h:ℝ)+1)^2 := by
    exact_mod_cast (show 400*k+(base i j)^2 ≤ 8800+(h+1)^2 by simp only [pow_two]; omega)
  have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
  have h₀ := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (sub_nonneg.mpr hb) unit_pos.le)
  unfold cost at hw'
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hB] at hw'
  push_cast at hw'
  have hx := p94_343_convert_price (r:=t) (a:=base i j) (v:=spanGap i j) (N:=B) (K:=k)
    (C:=amount z B l u) unit_pos (by linarith only [hw',h₀])
  have hd : 0.04*((base i j:ℝ)/40)^2 ≤ minEffort i j :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (RayCap.distance i j) 2) (by norm_num)
  have hm : floorV k + 0.04*((base i j:ℝ)/40)^2 ≤ minPrice i j k :=
    (add_le_add le_rfl hd).trans (le_max_right _ _)
  have hh' := mul_le_mul (pow_le_pow_left₀ (by positivity) (span_lower (hl.trans hi)
    hn.indices.2.2.2.2.1) 2) (amount_le hB hl hi hu hw hz)
    (mul_nonneg (Nat.cast_nonneg _) (val_nonneg _)) (sq_nonneg _)
  unfold Calc.pt floorV
  apply le_trans _ (add_le_add hm hh')
  unfold val floorV
  linarith only [hx]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end
end

/- V14NewRapidHighApply -/
section
/-! Compare the same trial bill with fee tests on correlated index ranges. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 22000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {s j t : ℕ} {m L β ξ c y : ℝ}

theorem bill_upper (hp : p.σ=5) (hs : 93 ≤ s) (hc : RowCode s m L β ξ c)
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

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Calc.Ray.Late
set_option maxHeartbeats 15000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {s i j k l u h B z t d g : ℕ}
variable {m L β ξ c y w : ℝ} {next : Bool}

theorem reject (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (ht : Check s t j) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (he : Enough t z B l u h d g) (hn : Necessary p next s i j k m L β ξ c y w) :
    False := by
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  let v := 0.04*(Calc.pt t)^2
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  rcases le_total v (minPrice i j k) with hv|hv
  · have hd := (bill_upper hp hs hc ht hv).trans_le hy
    linarith only [hd,hn.trial,hn.nonneg]
  have hB : 0 < B := he.1
  have hd := (hn.pressure _ (B:ℝ) _ hm (Sharp.trialM_pos hz) (start_point hl hi hw)
    (by positivity)).2
  have ha := allowance hl hi hu hj hw hz he hn
  have hx := Fee.cone_growth hp (centerLo s+node j) (minPrice_nn i j k) hv
  have hf := bill_upper hp hs hc ht (le_refl v)
  change v + _ ≤ _ at ha
  linarith only [hf,hx,ha,hn.trial,hy,hd]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- V14NewRapidHighRawApply -/
section
/-! The basic two-piece observation table suffices in the early interval.
The cone here is centered at the lower endpoint of the signal. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 22000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {s j t : ℕ} {m L β ξ c y : ℝ}


theorem basic_bill {l A q L v M : ℕ} (hp : p.σ=5) (hc : Basic l A q L v M)
    (hv : b0 (pt A) (pt q) 0=pt v) :
    bill p (pt l) (pt A) (pt q-0.025) (pt q) (pt L) 0 0.46 <
      0.04*leftEffort p (pt l+(pt q-0.025)) (pt 7100) := by
  obtain ⟨hg,hs⟩ := hc
  have ht := table_val hp hg
  obtain ⟨_,_,⟨_,h₀,h₁,_,_,hl,ha,_⟩,_⟩ := hg
  simp only [bill,hv]
  have he : pt l+(pt q-0.025)=pt (l+q-25) := by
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
    have hh : (q:ℝ) ≤ v := by exact_mod_cast h₀
    unfold pt;linarith only [hh]
  apply left_lower hp (by omega) (by omega)
  rw [sum_val (l+q-25)]

theorem early_upper (hp : p.σ=5) (hs : 93 ≤ s) (hc : RowCode s m L β ξ c)
    (ht : Early s j) (hy : 0.04*(pt 7100)^2 ≤ y) :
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
  have h := basic_bill hp ht hv
  rw [pt_length,pt_high,pt_start,hq,add_sub_cancel_right] at h
  have hx := h.trans_le (floor_cost hp le_rfl (by unfold pt; positivity) hy)
  cases hc <;> first | omega | exact hx

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Calc.Ray.Late
set_option maxHeartbeats 15000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {s i j k l u h B z t d g : ℕ}
variable {m L β ξ c y w : ℝ} {next : Bool}

theorem reject_early (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (ht : Early s j) (hm : Sharp.trialM z ≤ floorProb p s j m) (hz : 0 < z)
    (hl : 101 ≤ l) (hi : l ≤ i) (hu : i ≤ u) (hj : j ≤ h)
    (he : Enough 7100 z B l u h d g) (hn : Necessary p next s i j k m L β ξ c y w) :
    False := by
  have hw : β=(8:ℝ)/40 := by cases hc <;> first | omega | norm_num
  let v := 0.04*(Calc.pt 7100)^2
  have hy := hn.cone
  rw [←cone_cost_mean hp] at hy
  rcases le_total v (minPrice i j k) with hv|hv
  · have hd := (early_upper hp hs hc ht hv).trans_le hy
    linarith only [hd,hn.trial,hn.nonneg]
  have hB : 0 < B := he.1
  have hd := (hn.pressure _ (B:ℝ) _ hm (Sharp.trialM_pos hz) (start_point hl hi hw)
    (by positivity)).2
  have ha := allowance hl hi hu hj hw hz he hn
  have hx := Fee.cone_growth hp (centerLo s+node j) (minPrice_nn i j k) hv
  have hf := early_upper hp hs hc ht (le_refl v)
  change v + _ ≤ _ at ha
  linarith only [hf,hx,ha,hn.trial,hy,hd]

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Wits.Gaussian.V14.Geo.OuterTrial
end
end

/- V14NewRapidHighRaw93 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_346_row93_101 : Range (Early 93) 101 107 := fromFin (by decide +kernel)
private theorem p94_346_row93_107 : Range (Early 93) 107 113 := fromFin (by decide +kernel)
private theorem p94_346_row93_113 : Range (Early 93) 113 119 := fromFin (by decide +kernel)
private theorem p94_346_row93_119 : Range (Early 93) 119 123 := fromFin (by decide +kernel)
private theorem p94_346_row93 : Raw 93 := appendRange (appendRange p94_346_row93_101 p94_346_row93_107) (appendRange p94_346_row93_113 p94_346_row93_119)

private theorem p94_346_row94_101 : Range (Early 94) 101 107 := fromFin (by decide +kernel)
private theorem p94_346_row94_107 : Range (Early 94) 107 113 := fromFin (by decide +kernel)
private theorem p94_346_row94_113 : Range (Early 94) 113 119 := fromFin (by decide +kernel)
private theorem p94_346_row94_119 : Range (Early 94) 119 123 := fromFin (by decide +kernel)
private theorem p94_346_row94 : Raw 94 := appendRange (appendRange p94_346_row94_101 p94_346_row94_107) (appendRange p94_346_row94_113 p94_346_row94_119)

private theorem p94_346_row95_101 : Range (Early 95) 101 107 := fromFin (by decide +kernel)
private theorem p94_346_row95_107 : Range (Early 95) 107 113 := fromFin (by decide +kernel)
private theorem p94_346_row95_113 : Range (Early 95) 113 119 := fromFin (by decide +kernel)
private theorem p94_346_row95_119 : Range (Early 95) 119 123 := fromFin (by decide +kernel)
private theorem p94_346_row95 : Raw 95 := appendRange (appendRange p94_346_row95_101 p94_346_row95_107) (appendRange p94_346_row95_113 p94_346_row95_119)

private theorem p94_346_row96_101 : Range (Early 96) 101 107 := fromFin (by decide +kernel)
private theorem p94_346_row96_107 : Range (Early 96) 107 113 := fromFin (by decide +kernel)
private theorem p94_346_row96_113 : Range (Early 96) 113 119 := fromFin (by decide +kernel)
private theorem p94_346_row96_119 : Range (Early 96) 119 123 := fromFin (by decide +kernel)
private theorem p94_346_row96 : Raw 96 := appendRange (appendRange p94_346_row96_101 p94_346_row96_107) (appendRange p94_346_row96_113 p94_346_row96_119)

private theorem p94_346_row97_101 : Range (Early 97) 101 107 := fromFin (by decide +kernel)
private theorem p94_346_row97_107 : Range (Early 97) 107 113 := fromFin (by decide +kernel)
private theorem p94_346_row97_113 : Range (Early 97) 113 119 := fromFin (by decide +kernel)
private theorem p94_346_row97_119 : Range (Early 97) 119 123 := fromFin (by decide +kernel)
private theorem p94_346_row97 : Raw 97 := appendRange (appendRange p94_346_row97_101 p94_346_row97_107) (appendRange p94_346_row97_113 p94_346_row97_119)

private theorem p94_346_row98_101 : Range (Early 98) 101 107 := fromFin (by decide +kernel)
private theorem p94_346_row98_107 : Range (Early 98) 107 113 := fromFin (by decide +kernel)
private theorem p94_346_row98_113 : Range (Early 98) 113 119 := fromFin (by decide +kernel)
private theorem p94_346_row98_119 : Range (Early 98) 119 123 := fromFin (by decide +kernel)
private theorem p94_346_row98 : Raw 98 := appendRange (appendRange p94_346_row98_101 p94_346_row98_107) (appendRange p94_346_row98_113 p94_346_row98_119)

private theorem p94_346_row99_101 : Range (Early 99) 101 107 := fromFin (by decide +kernel)
private theorem p94_346_row99_107 : Range (Early 99) 107 113 := fromFin (by decide +kernel)
private theorem p94_346_row99_113 : Range (Early 99) 113 119 := fromFin (by decide +kernel)
private theorem p94_346_row99_119 : Range (Early 99) 119 123 := fromFin (by decide +kernel)
private theorem p94_346_row99 : Raw 99 := appendRange (appendRange p94_346_row99_101 p94_346_row99_107) (appendRange p94_346_row99_113 p94_346_row99_119)

private theorem p94_346_row100_101 : Range (Early 100) 101 107 := fromFin (by decide +kernel)
private theorem p94_346_row100_107 : Range (Early 100) 107 113 := fromFin (by decide +kernel)
private theorem p94_346_row100_113 : Range (Early 100) 113 119 := fromFin (by decide +kernel)
private theorem p94_346_row100_119 : Range (Early 100) 119 123 := fromFin (by decide +kernel)
private theorem p94_346_row100 : Raw 100 := appendRange (appendRange p94_346_row100_101 p94_346_row100_107) (appendRange p94_346_row100_113 p94_346_row100_119)

theorem raw93 : Range Raw 93 101 := by
  intro s hs hu
  by_cases h93 : s=93
  · subst s; exact p94_346_row93
  by_cases h94 : s=94
  · subst s; exact p94_346_row94
  by_cases h95 : s=95
  · subst s; exact p94_346_row95
  by_cases h96 : s=96
  · subst s; exact p94_346_row96
  by_cases h97 : s=97
  · subst s; exact p94_346_row97
  by_cases h98 : s=98
  · subst s; exact p94_346_row98
  by_cases h99 : s=99
  · subst s; exact p94_346_row99
  have h : s=100 := by omega
  subst s; exact p94_346_row100

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighRaw101 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_347_row101_101 : Range (Early 101) 101 107 := fromFin (by decide +kernel)
private theorem p94_347_row101_107 : Range (Early 101) 107 113 := fromFin (by decide +kernel)
private theorem p94_347_row101_113 : Range (Early 101) 113 119 := fromFin (by decide +kernel)
private theorem p94_347_row101_119 : Range (Early 101) 119 123 := fromFin (by decide +kernel)
private theorem p94_347_row101 : Raw 101 := appendRange (appendRange p94_347_row101_101 p94_347_row101_107) (appendRange p94_347_row101_113 p94_347_row101_119)

private theorem p94_347_row102_101 : Range (Early 102) 101 107 := fromFin (by decide +kernel)
private theorem p94_347_row102_107 : Range (Early 102) 107 113 := fromFin (by decide +kernel)
private theorem p94_347_row102_113 : Range (Early 102) 113 119 := fromFin (by decide +kernel)
private theorem p94_347_row102_119 : Range (Early 102) 119 123 := fromFin (by decide +kernel)
private theorem p94_347_row102 : Raw 102 := appendRange (appendRange p94_347_row102_101 p94_347_row102_107) (appendRange p94_347_row102_113 p94_347_row102_119)

private theorem p94_347_row103_101 : Range (Early 103) 101 107 := fromFin (by decide +kernel)
private theorem p94_347_row103_107 : Range (Early 103) 107 113 := fromFin (by decide +kernel)
private theorem p94_347_row103_113 : Range (Early 103) 113 119 := fromFin (by decide +kernel)
private theorem p94_347_row103_119 : Range (Early 103) 119 123 := fromFin (by decide +kernel)
private theorem p94_347_row103 : Raw 103 := appendRange (appendRange p94_347_row103_101 p94_347_row103_107) (appendRange p94_347_row103_113 p94_347_row103_119)

private theorem p94_347_row104_101 : Range (Early 104) 101 107 := fromFin (by decide +kernel)
private theorem p94_347_row104_107 : Range (Early 104) 107 113 := fromFin (by decide +kernel)
private theorem p94_347_row104_113 : Range (Early 104) 113 119 := fromFin (by decide +kernel)
private theorem p94_347_row104_119 : Range (Early 104) 119 123 := fromFin (by decide +kernel)
private theorem p94_347_row104 : Raw 104 := appendRange (appendRange p94_347_row104_101 p94_347_row104_107) (appendRange p94_347_row104_113 p94_347_row104_119)

private theorem p94_347_row105_101 : Range (Early 105) 101 107 := fromFin (by decide +kernel)
private theorem p94_347_row105_107 : Range (Early 105) 107 113 := fromFin (by decide +kernel)
private theorem p94_347_row105_113 : Range (Early 105) 113 119 := fromFin (by decide +kernel)
private theorem p94_347_row105_119 : Range (Early 105) 119 123 := fromFin (by decide +kernel)
private theorem p94_347_row105 : Raw 105 := appendRange (appendRange p94_347_row105_101 p94_347_row105_107) (appendRange p94_347_row105_113 p94_347_row105_119)

private theorem p94_347_row106_101 : Range (Early 106) 101 107 := fromFin (by decide +kernel)
private theorem p94_347_row106_107 : Range (Early 106) 107 113 := fromFin (by decide +kernel)
private theorem p94_347_row106_113 : Range (Early 106) 113 119 := fromFin (by decide +kernel)
private theorem p94_347_row106_119 : Range (Early 106) 119 123 := fromFin (by decide +kernel)
private theorem p94_347_row106 : Raw 106 := appendRange (appendRange p94_347_row106_101 p94_347_row106_107) (appendRange p94_347_row106_113 p94_347_row106_119)

private theorem p94_347_row107_101 : Range (Early 107) 101 107 := fromFin (by decide +kernel)
private theorem p94_347_row107_107 : Range (Early 107) 107 113 := fromFin (by decide +kernel)
private theorem p94_347_row107_113 : Range (Early 107) 113 119 := fromFin (by decide +kernel)
private theorem p94_347_row107_119 : Range (Early 107) 119 123 := fromFin (by decide +kernel)
private theorem p94_347_row107 : Raw 107 := appendRange (appendRange p94_347_row107_101 p94_347_row107_107) (appendRange p94_347_row107_113 p94_347_row107_119)

private theorem p94_347_row108_101 : Range (Early 108) 101 107 := fromFin (by decide +kernel)
private theorem p94_347_row108_107 : Range (Early 108) 107 113 := fromFin (by decide +kernel)
private theorem p94_347_row108_113 : Range (Early 108) 113 119 := fromFin (by decide +kernel)
private theorem p94_347_row108_119 : Range (Early 108) 119 123 := fromFin (by decide +kernel)
private theorem p94_347_row108 : Raw 108 := appendRange (appendRange p94_347_row108_101 p94_347_row108_107) (appendRange p94_347_row108_113 p94_347_row108_119)

theorem raw101 : Range Raw 101 109 := by
  intro s hs hu
  by_cases h101 : s=101
  · subst s; exact p94_347_row101
  by_cases h102 : s=102
  · subst s; exact p94_347_row102
  by_cases h103 : s=103
  · subst s; exact p94_347_row103
  by_cases h104 : s=104
  · subst s; exact p94_347_row104
  by_cases h105 : s=105
  · subst s; exact p94_347_row105
  by_cases h106 : s=106
  · subst s; exact p94_347_row106
  by_cases h107 : s=107
  · subst s; exact p94_347_row107
  have h : s=108 := by omega
  subst s; exact p94_347_row108

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighRaw109 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_348_row109_101 : Range (Early 109) 101 107 := fromFin (by decide +kernel)
private theorem p94_348_row109_107 : Range (Early 109) 107 113 := fromFin (by decide +kernel)
private theorem p94_348_row109_113 : Range (Early 109) 113 119 := fromFin (by decide +kernel)
private theorem p94_348_row109_119 : Range (Early 109) 119 123 := fromFin (by decide +kernel)
private theorem p94_348_row109 : Raw 109 := appendRange (appendRange p94_348_row109_101 p94_348_row109_107) (appendRange p94_348_row109_113 p94_348_row109_119)

private theorem p94_348_row110_101 : Range (Early 110) 101 107 := fromFin (by decide +kernel)
private theorem p94_348_row110_107 : Range (Early 110) 107 113 := fromFin (by decide +kernel)
private theorem p94_348_row110_113 : Range (Early 110) 113 119 := fromFin (by decide +kernel)
private theorem p94_348_row110_119 : Range (Early 110) 119 123 := fromFin (by decide +kernel)
private theorem p94_348_row110 : Raw 110 := appendRange (appendRange p94_348_row110_101 p94_348_row110_107) (appendRange p94_348_row110_113 p94_348_row110_119)

private theorem p94_348_row111_101 : Range (Early 111) 101 107 := fromFin (by decide +kernel)
private theorem p94_348_row111_107 : Range (Early 111) 107 113 := fromFin (by decide +kernel)
private theorem p94_348_row111_113 : Range (Early 111) 113 119 := fromFin (by decide +kernel)
private theorem p94_348_row111_119 : Range (Early 111) 119 123 := fromFin (by decide +kernel)
private theorem p94_348_row111 : Raw 111 := appendRange (appendRange p94_348_row111_101 p94_348_row111_107) (appendRange p94_348_row111_113 p94_348_row111_119)

private theorem p94_348_row112_101 : Range (Early 112) 101 107 := fromFin (by decide +kernel)
private theorem p94_348_row112_107 : Range (Early 112) 107 113 := fromFin (by decide +kernel)
private theorem p94_348_row112_113 : Range (Early 112) 113 119 := fromFin (by decide +kernel)
private theorem p94_348_row112_119 : Range (Early 112) 119 123 := fromFin (by decide +kernel)
private theorem p94_348_row112 : Raw 112 := appendRange (appendRange p94_348_row112_101 p94_348_row112_107) (appendRange p94_348_row112_113 p94_348_row112_119)

private theorem p94_348_row113_101 : Range (Early 113) 101 107 := fromFin (by decide +kernel)
private theorem p94_348_row113_107 : Range (Early 113) 107 113 := fromFin (by decide +kernel)
private theorem p94_348_row113_113 : Range (Early 113) 113 119 := fromFin (by decide +kernel)
private theorem p94_348_row113_119 : Range (Early 113) 119 123 := fromFin (by decide +kernel)
private theorem p94_348_row113 : Raw 113 := appendRange (appendRange p94_348_row113_101 p94_348_row113_107) (appendRange p94_348_row113_113 p94_348_row113_119)

private theorem p94_348_row114_101 : Range (Early 114) 101 107 := fromFin (by decide +kernel)
private theorem p94_348_row114_107 : Range (Early 114) 107 113 := fromFin (by decide +kernel)
private theorem p94_348_row114_113 : Range (Early 114) 113 119 := fromFin (by decide +kernel)
private theorem p94_348_row114_119 : Range (Early 114) 119 123 := fromFin (by decide +kernel)
private theorem p94_348_row114 : Raw 114 := appendRange (appendRange p94_348_row114_101 p94_348_row114_107) (appendRange p94_348_row114_113 p94_348_row114_119)

private theorem p94_348_row115_101 : Range (Early 115) 101 107 := fromFin (by decide +kernel)
private theorem p94_348_row115_107 : Range (Early 115) 107 113 := fromFin (by decide +kernel)
private theorem p94_348_row115_113 : Range (Early 115) 113 119 := fromFin (by decide +kernel)
private theorem p94_348_row115_119 : Range (Early 115) 119 123 := fromFin (by decide +kernel)
private theorem p94_348_row115 : Raw 115 := appendRange (appendRange p94_348_row115_101 p94_348_row115_107) (appendRange p94_348_row115_113 p94_348_row115_119)

private theorem p94_348_row116_101 : Range (Early 116) 101 107 := fromFin (by decide +kernel)
private theorem p94_348_row116_107 : Range (Early 116) 107 113 := fromFin (by decide +kernel)
private theorem p94_348_row116_113 : Range (Early 116) 113 119 := fromFin (by decide +kernel)
private theorem p94_348_row116_119 : Range (Early 116) 119 123 := fromFin (by decide +kernel)
private theorem p94_348_row116 : Raw 116 := appendRange (appendRange p94_348_row116_101 p94_348_row116_107) (appendRange p94_348_row116_113 p94_348_row116_119)

theorem raw109 : Range Raw 109 117 := by
  intro s hs hu
  by_cases h109 : s=109
  · subst s; exact p94_348_row109
  by_cases h110 : s=110
  · subst s; exact p94_348_row110
  by_cases h111 : s=111
  · subst s; exact p94_348_row111
  by_cases h112 : s=112
  · subst s; exact p94_348_row112
  by_cases h113 : s=113
  · subst s; exact p94_348_row113
  by_cases h114 : s=114
  · subst s; exact p94_348_row114
  by_cases h115 : s=115
  · subst s; exact p94_348_row115
  have h : s=116 := by omega
  subst s; exact p94_348_row116

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighRaw117 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

private theorem p94_349_row117_101 : Range (Early 117) 101 107 := fromFin (by decide +kernel)
private theorem p94_349_row117_107 : Range (Early 117) 107 113 := fromFin (by decide +kernel)
private theorem p94_349_row117_113 : Range (Early 117) 113 119 := fromFin (by decide +kernel)
private theorem p94_349_row117_119 : Range (Early 117) 119 123 := fromFin (by decide +kernel)
private theorem p94_349_row117 : Raw 117 := appendRange (appendRange p94_349_row117_101 p94_349_row117_107) (appendRange p94_349_row117_113 p94_349_row117_119)

private theorem p94_349_row118_101 : Range (Early 118) 101 107 := fromFin (by decide +kernel)
private theorem p94_349_row118_107 : Range (Early 118) 107 113 := fromFin (by decide +kernel)
private theorem p94_349_row118_113 : Range (Early 118) 113 119 := fromFin (by decide +kernel)
private theorem p94_349_row118_119 : Range (Early 118) 119 123 := fromFin (by decide +kernel)
private theorem p94_349_row118 : Raw 118 := appendRange (appendRange p94_349_row118_101 p94_349_row118_107) (appendRange p94_349_row118_113 p94_349_row118_119)

private theorem p94_349_row119_101 : Range (Early 119) 101 107 := fromFin (by decide +kernel)
private theorem p94_349_row119_107 : Range (Early 119) 107 113 := fromFin (by decide +kernel)
private theorem p94_349_row119_113 : Range (Early 119) 113 119 := fromFin (by decide +kernel)
private theorem p94_349_row119_119 : Range (Early 119) 119 123 := fromFin (by decide +kernel)
private theorem p94_349_row119 : Raw 119 := appendRange (appendRange p94_349_row119_101 p94_349_row119_107) (appendRange p94_349_row119_113 p94_349_row119_119)

private theorem p94_349_row120_101 : Range (Early 120) 101 107 := fromFin (by decide +kernel)
private theorem p94_349_row120_107 : Range (Early 120) 107 113 := fromFin (by decide +kernel)
private theorem p94_349_row120_113 : Range (Early 120) 113 119 := fromFin (by decide +kernel)
private theorem p94_349_row120_119 : Range (Early 120) 119 123 := fromFin (by decide +kernel)
private theorem p94_349_row120 : Raw 120 := appendRange (appendRange p94_349_row120_101 p94_349_row120_107) (appendRange p94_349_row120_113 p94_349_row120_119)

private theorem p94_349_row121_101 : Range (Early 121) 101 107 := fromFin (by decide +kernel)
private theorem p94_349_row121_107 : Range (Early 121) 107 113 := fromFin (by decide +kernel)
private theorem p94_349_row121_113 : Range (Early 121) 113 119 := fromFin (by decide +kernel)
private theorem p94_349_row121_119 : Range (Early 121) 119 123 := fromFin (by decide +kernel)
private theorem p94_349_row121 : Raw 121 := appendRange (appendRange p94_349_row121_101 p94_349_row121_107) (appendRange p94_349_row121_113 p94_349_row121_119)

private theorem p94_349_row122_101 : Range (Early 122) 101 107 := fromFin (by decide +kernel)
private theorem p94_349_row122_107 : Range (Early 122) 107 113 := fromFin (by decide +kernel)
private theorem p94_349_row122_113 : Range (Early 122) 113 119 := fromFin (by decide +kernel)
private theorem p94_349_row122_119 : Range (Early 122) 119 123 := fromFin (by decide +kernel)
private theorem p94_349_row122 : Raw 122 := appendRange (appendRange p94_349_row122_101 p94_349_row122_107) (appendRange p94_349_row122_113 p94_349_row122_119)

private theorem p94_349_row123_101 : Range (Early 123) 101 107 := fromFin (by decide +kernel)
private theorem p94_349_row123_107 : Range (Early 123) 107 113 := fromFin (by decide +kernel)
private theorem p94_349_row123_113 : Range (Early 123) 113 119 := fromFin (by decide +kernel)
private theorem p94_349_row123_119 : Range (Early 123) 119 123 := fromFin (by decide +kernel)
private theorem p94_349_row123 : Raw 123 := appendRange (appendRange p94_349_row123_101 p94_349_row123_107) (appendRange p94_349_row123_113 p94_349_row123_119)

theorem raw117 : Range Raw 117 124 := by
  intro s hs hu
  by_cases h117 : s=117
  · subst s; exact p94_349_row117
  by_cases h118 : s=118
  · subst s; exact p94_349_row118
  by_cases h119 : s=119
  · subst s; exact p94_349_row119
  by_cases h120 : s=120
  · subst s; exact p94_349_row120
  by_cases h121 : s=121
  · subst s; exact p94_349_row121
  by_cases h122 : s=122
  · subst s; exact p94_349_row122
  have h : s=123 := by omega
  subst s; exact p94_349_row123

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighRaw -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
set_option maxHeartbeats 700000000
set_option maxRecDepth 46000
set_option Elab.async false

theorem allRaw : Range Raw 93 124 :=
  appendRange (appendRange raw93 raw101) (appendRange raw109 raw117)

end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray.Late
open Wits.Gaussian.V14.Geo.OuterTrial.Calc.Ray
end

/- V14NewRapidHighTiles -/
section
/-! Ten rectangular fee estimates, applied to the entire interval of negative
displacements. The multiplier on each rectangle is a positive integer. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Calc.Ray.Late
set_option maxHeartbeats 150000000
set_option maxRecDepth 38000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ}
variable {m L β ξ c y w : ℝ} {next : Bool}

theorem strip194 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 194 ≤ j) (hh : j ≤ 223) (hd : i+15 < j)
    (ht : Check s 5450 j) (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=101) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  by_cases h139 : i ≤ 139
  · exact reject (z:=103) (l:=101) (u:=139) (B:=1) (d:=121) (g:=281)
      hp hc hs ht hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact reject (z:=103) (l:=140) (u:=207) (B:=1) (d:=82) (g:=476)
    hp hc hs ht hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

theorem strip131 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 131 ≤ j) (hh : j ≤ 187) (hd : i+15 < j)
    (ht : Check s 7000 j) (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=77) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  by_cases h101 : i ≤ 101
  · exact reject (z:=79) (l:=101) (u:=101) (B:=16) (d:=85) (g:=317)
      hp hc hs ht hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h107 : i ≤ 107
  · exact reject (z:=79) (l:=102) (u:=107) (B:=8) (d:=84) (g:=322)
      hp hc hs ht hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h133 : i ≤ 133
  · exact reject (z:=79) (l:=108) (u:=133) (B:=4) (d:=78) (g:=352)
      hp hc hs ht hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h169 : i ≤ 169
  · exact reject (z:=79) (l:=134) (u:=169) (B:=2) (d:=52) (g:=482)
      hp hc hs ht hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact reject (z:=79) (l:=170) (u:=171) (B:=1) (d:=16) (g:=662)
    hp hc hs ht hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

theorem strip188 (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 93 ≤ s)
    (hj : 188 ≤ j) (hh : j ≤ 193) (hd : i+15 < j)
    (ht : Check s 7000 j) (hn : Necessary p next s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hm⟩ := row_credit (w:=100) (q:=98) (n:=2) hp hc hs
    (by decide) (by decide) hj (by decide +kernel)
  have hi := hn.indices.2.1
  by_cases h110 : i ≤ 110
  · exact reject (z:=100) (l:=101) (u:=110) (B:=32) (d:=91) (g:=311)
      hp hc hs ht hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  by_cases h160 : i ≤ 160
  · exact reject (z:=100) (l:=111) (u:=160) (B:=4) (d:=81) (g:=361)
      hp hc hs ht hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn
  exact reject (z:=100) (l:=161) (u:=177) (B:=1) (d:=31) (g:=611)
    hp hc hs ht hm (by decide) (by decide) (by omega) (by omega) hh (by decide +kernel) hn

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Toll
open Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
end

/- V14NewRapidHighPosition -/
section

/-! Combine the prefix cut with the upper effort inequality. All
bounds on the displacement are derived before the gain tests. -/
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open FineGate GateCount
set_option maxHeartbeats 20000000
set_option maxRecDepth 36000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w : ℝ}

private theorem p94_352_ceilings : ∀ t : Fin 124, Calc.Ray.stop t ≤ 224 ∧
    (t.val < 50 → Calc.Ray.stop t ≤ 186) ∧
    (t.val < 60 → Calc.Ray.stop t ≤ 190) ∧
    (t.val < 70 → Calc.Ray.stop t ≤ 196) ∧
    (t.val < 90 → Calc.Ray.stop t ≤ 205) ∧
    (t.val < 100 → Calc.Ray.stop t ≤ 212) := by decide +kernel

private theorem p94_352_edge {n a b : ℕ}
    (hc : 400*k + base i j * base i j < riskUnits s j + (j+1)*(j+1))
    (hb : j+1 ≤ b) (hg : a ≤ k) (ht : 8800+b*b ≤ 400*a+(n+1)*(n+1)) :
    i ≤ j+n := by
  by_contra! hi
  have hd : n+1 ≤ base i j := by unfold base; omega
  have hd' := Nat.mul_le_mul hd hd
  have hb' := Nat.mul_le_mul hb hb
  have hr := risk_max s j
  omega

structure OuterRange (s i j k : ℕ) : Prop where
  offset : 131 ≤ j ∧ j < 224
  risk : k < 148
  start : 23000 ≤ radius s j
  first : i ≤ j+182
  second : 80 ≤ k → i ≤ j+166
  third : 105 ≤ k → i ≤ j+132
  step0 : j+132 < i → 25500 ≤ radius s j
  step1 : j+143 < i → 28000 ≤ radius s j
  step2 : j+150 < i → 30500 ≤ radius s j
  step3 : j+160 < i → 35500 ≤ radius s j
  step4 : j+170 < i → 38000 ≤ radius s j

theorem outer_range (hp : p.σ=5) (hc : RowCode s m L β ξ c) (hs : 40 ≤ s)
    (hk : 65 ≤ k) (hn : Necessary p false s i j k m L β ξ c y w) : OuterRange s i j k := by
  have ht := Calc.Ray.restrict hp hc hn
  have hc' := (cap_nat s i j k).mp ((capped_exact s i j k).mpr hn.upper)
  have hr := risk_max s j
  obtain ⟨hm,ha,hb,hd,he,hf⟩ := p94_352_ceilings ⟨s,hn.indices.1⟩
  have hj : j+1 ≤ 224 := Nat.le_trans ht hm
  have hj' : 131 ≤ j := by
    by_contra! hj''
    have hu := Nat.mul_le_mul (show j+1 ≤ 131 by omega) (show j+1 ≤ 131 by omega)
    omega
  have hi := Nat.mul_le_mul hj hj
  refine ⟨⟨hj',hj⟩,by omega,by unfold radius; omega,
    p94_352_edge hc' hj hk (by decide),fun h => p94_352_edge hc' hj h (by decide),
    fun h => p94_352_edge hc' hj h (by decide),?_,?_,?_,?_,?_⟩
  · intro hi'
    have hu : 50 ≤ s := by
      by_contra! hu
      exact Nat.not_le_of_gt hi' (p94_352_edge hc' (Nat.le_trans ht (ha hu)) hk (by decide))
    unfold radius
    omega
  · intro hi'
    have hu : 60 ≤ s := by
      by_contra! hu
      exact Nat.not_le_of_gt hi' (p94_352_edge hc' (Nat.le_trans ht (hb hu)) hk (by decide))
    unfold radius
    omega
  · intro hi'
    have hu : 70 ≤ s := by
      by_contra! hu
      exact Nat.not_le_of_gt hi' (p94_352_edge hc' (Nat.le_trans ht (hd hu)) hk (by decide))
    unfold radius
    omega
  · intro hi'
    have hu : 90 ≤ s := by
      by_contra! hu
      exact Nat.not_le_of_gt hi' (p94_352_edge hc' (Nat.le_trans ht (he hu)) hk (by decide))
    unfold radius
    omega
  intro hi'
  have hu : 100 ≤ s := by
    by_contra! hu
    exact Nat.not_le_of_gt hi' (p94_352_edge hc' (Nat.le_trans ht (hf hu)) hk (by decide))
  unfold radius
  omega

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
open Wits.Gaussian.V14.Geo.OuterTrial.Gain
end

/- V14NewRapidHigh50Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High50
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_358_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High50
end

/- V14NewRapidHigh50 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_359_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high50 : Quote := ⟨55,79,40,830103483316929792,326912381397051001,727,344,78,72782577330947227648⟩
theorem high50_ok : Good high50 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_359_use_entries (q:=high50) (h:=690) (by decide +kernel) Acc.High50.trialOK_here Acc.High50.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end

/- V14NewRapidHigh147Parts -/
section
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.High147
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false

private theorem p94_365_introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv



end Wits.Gaussian.V14.Saving.Hard.Price.Acc.High147
end

/- V14NewRapidHigh147 -/
section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
set_option maxHeartbeats 90000000
set_option maxRecDepth 40000
set_option Elab.async false
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem p94_366_use_entries {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩

def high147 : Quote := ⟨50,147,40,1106804644422573056,856101527741821543,791,371,90,142947381954091745280⟩
theorem high147_ok : Good high147 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    p94_366_use_entries (q:=high147) (h:=750) (by decide +kernel) Acc.High147.trialOK_here Acc.High147.pricing⟩


end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rapid
end
