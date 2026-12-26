/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14NewRapidRowsLowerCoupon_T
public import WitsBenchmark.BP_V14NewRapidRows60Pack5_M

@[expose] public section

/- Schedule -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid (radius)
set_option maxHeartbeats 45000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {s i j k C G d D n J A B r R0 : ℕ}

def Authorize (C G J d k n : ℕ) : Prop :=
  n ≤ G ∨ 20*n ≤ 5*d+4*J ∨ 53*(20*n-5*d)^2+912*C ≤ 912*(400*k+d^2)
instance (C G J d k n : ℕ) : Decidable (Authorize C G J d k n) := by
  unfold Authorize
  infer_instance

structure Conditions (p : Parameters) (s i j k C G : ℕ) : Prop where
  hj : 109 ≤ j
  hJ : j ≤ 181
  hd : 52 ≤ i-j
  hD : i-j ≤ 165
  cap : 400*k+(i-j)*(i-j)<C+(j+1)*(j+1)
  load : 16800 < 100*(i-j+1)+82*(j+1)
  strong : i-j ≤ 68 → 16800 < 100*(i-j+1)+80*(j+1)
  bills : ∀ d J n, d ≤ i-j → J ≤ j → Authorize C G J d k n → RowsLower.Bills p s i j k n

theorem distance35 {T : ℝ → ℝ} {x q u : ℝ}
    (hc : Candidate T (R (p.fit T)) x q u) (hd : 4.11 < u-x)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hr : R (p.fit T) u < 0.35)
    (hg : 4.2 < u-x-Saving.Near.rate q*q) :
    1.3 < u-(x+q) := by
  rcases le_total q 3.625 with h|h
  · unfold Saving.Near.rate at hg
    split at hg <;> linarith
  have h₀ : 0 ≤ R (p.fit T) x := integral_nonneg fun _ => sq_nonneg _
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.625) h 2
  by_contra! hu
  have h₂ : 0 ≤ 1.3+(u-(x+q)) := by linarith only [hd,hq.2]
  linarith only [hc.low,h₀,h₁,hr,mul_nonneg (sub_nonneg.mpr hu) h₂]

theorem issue {T : ℝ → ℝ} {t x q U : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t x)
    (ho : Reach T (R (p.fit T)) x q)
    (hc : Candidate T (R (p.fit T)) x q U)
    (ha : x ∈ Icc (centerLo s) (centerHi s))
    (hh : TieBox i j k q (U-(x+q)) (R (p.fit T) U)) (hij : j ≤ i)
    (hj : 109 ≤ j) (hJ : j ≤ 181) (hU : i ≤ j+165)
    (hr : R (p.fit T) x < (C:ℝ)/40000)
    (hD : 1.3 < U-(x+q))
    (hl : 4.2 < U-x-Saving.Near.rate q*q)
    (hg : (G:ℝ)/10 ≤ U-leftSignal T (x+q)) : Conditions p s i j k C G := by
  have hd₀ := hh.dCell
  unfold floorD node at hd₀
  have hq := hh.qCell
  unfold node at hq
  have hd : 52 ≤ i-j := by
    have h : j+51 < i := by
      exact_mod_cast (show (j:ℝ)+51 < i by linarith only [hD,hd₀.2])
    omega
  have hL : 16800 < 100*(i-j+1)+82*(j+1) := by
    have h : 4.2 < U-(x+q)+0.82*q := by
      unfold Saving.Near.rate at hl
      split at hl <;> linarith only [hl,ho.lower]
    have he : (16800:ℝ) < 100*(((i-j:ℕ):ℝ)+1)+82*((j:ℝ)+1) := by
      rw [Nat.cast_sub hij]
      linarith only [h,hd₀.2,hq.2]
    exact_mod_cast he
  have hS (h : i-j ≤ 68) : 16800 < 100*(i-j+1)+80*(j+1) := by
    have h' : ((i-j:ℕ):ℝ) ≤ 68 := by exact_mod_cast h
    rw [Nat.cast_sub hij] at h'
    have he : (16800:ℝ) < 100*(((i-j:ℕ):ℝ)+1)+80*((j:ℝ)+1) := by
      rw [Nat.cast_sub hij]
      unfold Saving.Near.rate at hl
      split at hl
      · rename_i h3
        linarith only [h3,h',hl,hd₀.2]
      linarith only [hl,hd₀.2,hq.2]
    exact_mod_cast he
  have hu : 0.8*q ≤ x+q-leftSignal T (x+q) := by
    have h := ho.slab q ⟨by linarith only [ho.lower],le_rfl⟩
    simp only [sideValue,if_true] at h
    linarith only [h.2.2.2.1]
  have hD₀ : ((i-j:ℕ):ℝ)/40 ≤ U-(x+q) := by
    rw [Nat.cast_sub hij]
    linarith only [hd₀.1]
  refine ⟨hj,hJ,hd,by omega,?_,hL,hS,?_⟩
  · have hv := hh.vCell.1
    unfold floorV at hv
    have hq' : q^2 ≤ (((j:ℝ)+1)/40)^2 :=
      pow_le_pow_left₀ (by linarith only [ho.lower]) (by linarith only [hq.2]) 2
    have h := pow_le_pow_left₀ (by positivity) hD₀ 2
    have he : 400*(k:ℝ)+((i-j:ℕ):ℝ)*((i-j:ℕ):ℝ) < C+((j:ℝ)+1)*(j+1) := by
      linarith only [hr,hq',h,hv,hc.high]
    exact_mod_cast he
  have h₀ := Wits.Gaussian.V14.Geo.OuterTrial.RowsLower.price_from_trace ho hc hr hh.vCell.1
  intro d J n hdl hJl he
  refine RowsLower.bills ht hp hk hi ho hc ha hh hij ?_
  have hD' : (d:ℝ)/40 ≤ U-(x+q) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdl) (by norm_num)).trans hD₀
  have hU' : 0 ≤ x+q-leftSignal T (x+q) := by linarith only [hu,ho.lower]
  rcases he with he|he|he
  · have hn : (n:ℝ) ≤ G := by exact_mod_cast he
    linarith only [hg,hn]
  · have hn : 20*(n:ℝ) ≤ 5*d+4*J := by exact_mod_cast he
    have hq' : (J:ℝ) ≤ j := by exact_mod_cast hJl
    linarith only [hn,hD',hu,hq',hq.1]
  by_cases h : 20*n ≤ 5*d
  · have hn : 20*(n:ℝ) ≤ 5*d := by exact_mod_cast h
    linarith only [hn,hD',hU']
  have hn := Nat.cast_le (α:=ℝ) |>.mpr he
  push_cast [Nat.cast_sub (show 5*d ≤ 20*n by omega)] at hn
  have h₂ := pow_le_pow_left₀ (by positivity) hD' 2
  by_contra! hx
  have h₃ := pow_le_pow_left₀ hU'
    (show x+q-leftSignal T (x+q) ≤ (20*(n:ℝ)-5*d)/200 by linarith only [hD',hx]) 2
  linarith only [h₀,hn,h₂,h₃]


/-- A price offer used on an interval ending at the supplied upper radius. -/
structure Offer where
  q : Quote
  good : Good q
  upper : ℕ

def Prices (C G k J D R0 : ℕ) (b : Policy) : ℕ → List Offer → Prop
  | r, [] => R0 < r
  | r, g::gs =>
    g.upper % 25 = 0 ∧ k ≤ g.q.k ∧ Authorize C G J b.L k g.q.m ∧
    Region b g.q k r g.upper D ∧ Prices C G k J D R0 b (g.upper+25) gs

instance (C G k J D R0 : ℕ) (b : Policy) (r : ℕ) (gs : List Offer) :
    Decidable (Prices C G k J D R0 b r gs) := by
  induction gs generalizing r with
  | nil => rw [Prices];infer_instance
  | cons g gs ih =>
    haveI := ih (g.upper+25)
    rw [Prices]
    infer_instance

theorem prices_sound {b : Policy} {gs : List Offer}
    (hp : p.σ=5) (h : Conditions p s i j k C G)
    (hb : Facts b) (hl : b.L ≤ i-j) (hu : i-j ≤ D) (hk : k < b.K) (hj : J ≤ j)
    (hprices : Prices C G k J D R0 b r gs) (hr : r ≤ radius s j)
    (hR : radius s j ≤ R0) : False := by
  induction gs generalizing r with
  | nil =>
    rw [Prices] at hprices
    omega
  | cons g gs ih =>
    rw [Prices] at hprices
    obtain ⟨hm,hk',ha,ht,htail⟩ := hprices
    rcases le_or_gt (radius s j) g.upper with hh|hh
    · have hd := h.hd
      have hu' := h.hD
      have hj' := h.hJ
      exact reject (s:=s) (i:=i) (j:=j) (k:=k) hp hb g.good ht (by omega) (by omega) hr hh hl hu
        le_rfl hk' hk (h.bills b.L J g.q.m hl hj ha)
    apply ih htail
    have hd := Nat.mod_add_div g.upper 25
    unfold radius at hh ⊢
    omega

/-- J is a lower bound on the q-cell throughout the current displacement strip. -/
def FloorOK (C k L D J : ℕ) : Prop :=
  J ≤ 109 ∨ C+J*J ≤ 400*k+L*L ∨ 100*(D+1)+82*J ≤ 16800 ∨
    (D ≤ 68 ∧ 100*(D+1)+80*J ≤ 16800)
instance (C k L D J : ℕ) : Decidable (FloorOK C k L D J) := by
  unfold FloorOK
  infer_instance

theorem correct_floor (h : Conditions p s i j k C G)
    (hl : d ≤ i-j) (hu : i-j ≤ D) (hf : FloorOK C k d D J) : J ≤ j := by
  by_contra! hj
  rcases hf with hf|hf|hf|⟨hf,he⟩
  · exact not_le_of_gt hj (hf.trans h.hj)
  · have hx := h.cap
    have h₁ := Nat.mul_le_mul hl hl
    have h₂ := Nat.mul_le_mul (show j+1 ≤ J by omega) (show j+1 ≤ J by omega)
    omega
  · have hx := h.load
    omega
  have hx := h.strong (hu.trans hf)
  omega

structure Strip where
  b : Policy
  D : ℕ
  J : ℕ
  quotes : List Offer

def Schedule (C G k A B : ℕ) : ℕ → List Strip → Prop
  | d, [] => 165 < d ∨ C+182*182 ≤ 400*k+d*d
  | d, a::xs =>
    a.b.L=d ∧ Valid a.b ∧ k < a.b.K ∧ FloorOK C k d a.D a.J ∧
    Prices C G k a.J a.D (radius B 181) a.b (radius A a.J) a.quotes ∧
    Schedule C G k A B (a.D+1) xs

instance (C G k A B d : ℕ) (xs : List Strip) :
    Decidable (Schedule C G k A B d xs) := by
  induction xs generalizing d with
  | nil => rw [Schedule];infer_instance
  | cons a xs ih =>
    haveI := ih (a.D+1)
    rw [Schedule]
    infer_instance

theorem schedule_sound {xs : List Strip}
    (hp : p.σ=5) (h : Conditions p s i j k C G)
    (hA : A ≤ s) (hB : s ≤ B)
    (hs : Schedule C G k A B d xs) (hl : d ≤ i-j) : False := by
  induction xs generalizing d with
  | nil =>
    rw [Schedule] at hs
    rcases hs with hs|hs
    · exact not_le_of_gt hs (hl.trans h.hD)
    have hp' := h.cap
    have hj := h.hJ
    have h₁ := Nat.mul_le_mul hl hl
    have h₂ := Nat.mul_le_mul (show j+1 ≤ 182 by omega) (show j+1 ≤ 182 by omega)
    omega
  | cons a xs ih =>
    rw [Schedule] at hs
    obtain ⟨he,hb,hk,hf,hp',hs'⟩ := hs
    rcases le_or_gt (i-j) a.D with hx|hx
    · have hj := correct_floor h hl hx hf
      have hJ := h.hJ
      exact prices_sound hp h (facts hb) (he.le.trans hl) hx hk hj hp'
        (by unfold radius;omega) (by unfold radius;omega)
    exact ih hs' hx

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
end

/- Packs -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsSmoothOrders.coarse42_34_39
private theorem trial0 : blockTotal (blockTerm 42 62644544853529616384 690) 138 = 2747415261180124556005957136211 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 42 62644544853529616384 690) (138+x)) 138 = 48580205570029760773090126304265 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 42 62644544853529616384 690) (276+x)) 138 = 534199172825386682070340597494208 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 42 62644544853529616384 690) (414+x)) 138 = 3080043954366521650424050639663503 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 42 62644544853529616384 690) (552+x)) 138 = 3346431131491386582008516414134256 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (0+x)) 100 = 41259476526382469314988196410686869019642825552133247040847 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (0+x)) (100+x)) 100 = 617587406290182958633512126245800713965697579875859345109855 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (0+x)) (200+x)) 100 = 7324508631216569455307004926662790269620759196500192066962033 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (0+x)) (300+x)) 100 = 69528628906171626557748672337834137728451271537679285253195602 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (0+x)) (400+x)) 100 = 538795063473319985375709243741020532072717164875450262541859886 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (500+x)) 100 = 3564781268237414287433346834653656939333511457403987761047276100 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (500+x)) (100+x)) 100 = 23219559913364450578370773465393722886528928617479829150603938114 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (500+x)) (200+x)) 100 = 83411556370692207311713227478675270974482616120260451016076099171 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (500+x)) (300+x)) 100 = 23359949837840556541424164274099790931001176331094650501761643736 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (500+x)) (400+x)) 100 = 3758073444224475562841242684707766650830798006873556244598876943 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (1000+x)) 100 = 476529512071135674966834789933728505503976041138544306886910475 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (1000+x)) (100+x)) 100 = 47534072764871754633519807247064057952553334166203634011718765 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (1000+x)) (200+x)) 100 = 3710216409790374423992452150375656537088816118529566389123193 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (1000+x)) (300+x)) 100 = 226404787359869660576294732447526527239876524386381392637966 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (1000+x)) (400+x)) 100 = 10797668191760376983918807360055417191692600543403143685453 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (1500+x)) 100 = 402382123340619027207937042417679602360879525417764358703 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (1500+x)) (100+x)) 100 = 11714545971357848411721911081299730243592697987207404085 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (1500+x)) (200+x)) 100 = 266383584217751621415230516940639818931429815495360615 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (1500+x)) (300+x)) 100 = 4730479011073193756557275111919124650300527579630210 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 42 991512493961888512 39 738 (fun _ => (690,62644544853529616384))) (1500+x)) (400+x)) 100 = 65590744188383588986215997154906459124175065722891 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsSmoothOrders.coarse42_34_39
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsSmoothOrders.coarse42_32_39
private theorem trial0 : blockTotal (blockTerm 42 62644544853529616384 685) 137 = 2683684041977997750470835123660 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 42 62644544853529616384 685) (137+x)) 137 = 46688264660337178585901371569463 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 42 62644544853529616384 685) (274+x)) 137 = 508160141794200629784802919363538 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 42 62644544853529616384 685) (411+x)) 137 = 2907890690655831779506861044555222 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 42 62644544853529616384 685) (548+x)) 137 = 3150008485731290848610795780633465 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (0+x)) 100 = 41291466036711727238145743310780620895809406757894137183819 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (0+x)) (100+x)) 100 = 618378518202278393766436479125863111504407519311299169127430 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (0+x)) (200+x)) 100 = 7340227172871777713998910027395091527353800587009801998351459 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (0+x)) (300+x)) 100 = 69784849187783121489590965891887531437958064595540894139690208 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (0+x)) (400+x)) 100 = 542366253270348044995407630268834890980929726462040077579425070 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (500+x)) 100 = 3611645484440486009150131709013439723089878438432464704029661357 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (500+x)) (100+x)) 100 = 24020248423732884532931978069080820126938943896246710037327657420 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (500+x)) (200+x)) 100 = 79469501478305906747905413397305812319044820866533161699749739474 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (500+x)) (300+x)) 100 = 21038418708950966137701240880564581849993961836485218000476234458 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (500+x)) (400+x)) 100 = 3382273348005354136269335671714539646746563443295382515086189128 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (1000+x)) 100 = 428998319300934275489439355510641654184896710864444800020852456 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (1000+x)) (100+x)) 100 = 42795574313180804735719655494781287955957802307618037307890400 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (1000+x)) (200+x)) 100 = 3340393119394518141143939983869431369536770714042958940025496 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (1000+x)) (300+x)) 100 = 203837735517262262190102423161495533029288331451608598229960 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (1000+x)) (400+x)) 100 = 9721405170746146584012800005891996022320970787433579455011 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (1500+x)) 100 = 362274491715719039021026710096068995483749050097163430801 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (1500+x)) (100+x)) 100 = 10546893003897482660217010487894985200677094452120921921 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (1500+x)) (200+x)) 100 = 239831673271151978526836454208484770101544566180081169 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (1500+x)) (300+x)) 100 = 4258966257218727844573700413158213664425704331335798 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 42 968454063869751552 39 733 (fun _ => (685,62644544853529616384))) (1500+x)) (400+x)) 100 = 59052955447671876569727326464393952993788764568860 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsSmoothOrders.coarse42_32_39
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsSmoothOrders.coarse42_31_39
private theorem trial0 : blockTotal (blockTerm 42 65856399350145826816 680) 136 = 2621320404611944374829044828042 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 42 65856399350145826816 680) (136+x)) 136 = 44866709240431788019369361404847 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 42 65856399350145826816 680) (272+x)) 136 = 483620601089940488262546909870865 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 42 65856399350145826816 680) (408+x)) 136 = 2770760473632893145925914209496107 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 42 65856399350145826816 680) (544+x)) 136 = 3098836927761457480519381769602855 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (0+x)) 100 = 41325070041432227056656377346339341704749672643024475504453 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (0+x)) (100+x)) 100 = 619210432637372273696418152272722283166857550088356639235619 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (0+x)) (200+x)) 100 = 7356786292217784632141484245346836869030529290078547591333961 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (0+x)) (300+x)) 100 = 70055643405544189794101515197588995460438477963000484553087657 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (0+x)) (400+x)) 100 = 546164100533945098257029314282324834933510459320614035275941003 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (500+x)) 100 = 3662186617013738260813614849497189128290321679123614171398691669 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (500+x)) (100+x)) 100 = 24926751584606197340998495526901981248627119529950445745879963951 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (500+x)) (200+x)) 100 = 78041947991325893243153916242690325450941028930876098798818731013 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (500+x)) (300+x)) 100 = 19935231367913864856586476374069645673103958614123124833911557435 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (500+x)) (400+x)) 100 = 3201118166237912427515962551196661974821966909202436866788975817 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (1000+x)) 100 = 406031934985859771053757900356988387435664547918715610535281042 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (1000+x)) (100+x)) 100 = 40505219841421580289657128190138984997375659050152811592627082 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (1000+x)) (200+x)) 100 = 3161630661964613428399695840541814589572330345726024678364447 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (1000+x)) (300+x)) 100 = 192929374020976150090814420157027450829823849393330123075307 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (1000+x)) (400+x)) 100 = 9201165515349374249945876158480193308152102487208448388820 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (1500+x)) 100 = 342887425429647957746227812940756740100462169269340737509 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (1500+x)) (100+x)) 100 = 9982477583532924958657927884323380282458380494690802403 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (1500+x)) (200+x)) 100 = 226997116755083320593587691323652765721640391925628016 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (1500+x)) (300+x)) 100 = 4031048308083878749459655507121393835328296008786086 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 42 945395633777614592 39 728 (fun _ => (680,65856399350145826816))) (1500+x)) (400+x)) 100 = 55892745274216132162246079688703688274273927708429 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsSmoothOrders.coarse42_31_39
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsSmoothOrders.coarse43_30_32
private theorem trial0 : blockTotal (blockTerm 43 86701969880810192896 660) 132 = 2499897418378670839626627159544 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 43 86701969880810192896 660) (132+x)) 132 = 40070406190129497295148503967349 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 43 86701969880810192896 660) (264+x)) 132 = 416065687437797413020509963070613 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 43 86701969880810192896 660) (396+x)) 132 = 2445198585105781125489457512040523 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 43 86701969880810192896 660) (528+x)) 132 = 3296829531540548608308428787375338 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (0+x)) 100 = 75912052812411947758034203300790589225070937861714595068739 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (0+x)) (100+x)) 100 = 1058275398061082956812603890071356248229223207445296745307201 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (0+x)) (200+x)) 100 = 11761761449422222354201745037602097143275103589344675388019101 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (0+x)) (300+x)) 100 = 105607239518196850331419298520179820857277196974152489769048714 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (0+x)) (400+x)) 100 = 786449780567519438331178044605718658360449920921236769048726700 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (500+x)) 100 = 5177604454179143140634795922249262046894895324827680239953941007 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (500+x)) (100+x)) 100 = 38900291459730847378461288632163222583015127668065566550898412705 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (500+x)) (200+x)) 100 = 64750179743408780329451320034697879926359705237063915908308089756 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (500+x)) (300+x)) 100 = 12976458592193777774170050841222587343553204564896668379627834332 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (500+x)) (400+x)) 100 = 1983251658711265520352015803969297649605938676159414700506480125 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (1000+x)) 100 = 239796477853288912897324671991581402917075663391610750349584746 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (1000+x)) (100+x)) 100 = 22779608180598465129048772903829575762867704612343961558212705 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (1000+x)) (200+x)) 100 = 1692703203040118437299196839829606961389426643585646021992289 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (1000+x)) (300+x)) 100 = 98325936049321274739888238587656703929603203952501125681962 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (1000+x)) (400+x)) 100 = 4463675211161060322617771517754830866584748837560911107097 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (1500+x)) 100 = 158330180127218369447477369703147131432313591252234388224 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (1500+x)) (100+x)) 100 = 4387287176386342062469342563267216156428618682089852213 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (1500+x)) (200+x)) 100 = 94952727615373798940592357058146966105166180521056580 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (1500+x)) (300+x)) 100 = 1604792959461009195535103288539082364150679954611670 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 43 1222096794883258112 32 707 (fun _ => (660,86701969880810192896))) (1500+x)) (400+x)) 100 = 21176571085359072749091130352491009647556568541217 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsSmoothOrders.coarse43_30_32
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsSmoothOrders.coarse43_29_34
private theorem trial0 : blockTotal (blockTerm 43 72782577330947227648 665) 133 = 2559828923720082414574962016204 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 43 72782577330947227648 665) (133+x)) 133 = 41712752360927520084540060026758 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 43 72782577330947227648 665) (266+x)) 133 = 436932584051525536179041896655261 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 43 72782577330947227648 665) (399+x)) 133 = 2519773666638287770437400738754425 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 43 72782577330947227648 665) (532+x)) 133 = 3033755889327883166171725544337261 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (0+x)) 100 = 64376812561937378551278926394771204721664974034096142190756 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (0+x)) (100+x)) 100 = 915742015169661383272594866220099785658034977797526318553582 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (0+x)) (200+x)) 100 = 10368890237449267364264687619925375200503130174702022265867223 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (0+x)) (300+x)) 100 = 94642332601948382716167866927654754098906052417529826370954314 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (0+x)) (400+x)) 100 = 713932100639110869769181420296949766183283680038578928574777101 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (500+x)) 100 = 4725132626016440401042184455392035063945928253222517507699642655 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (500+x)) (100+x)) 100 = 34442122765603691257471684412162066732787746820253628153956990343 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (500+x)) (200+x)) 100 = 63915540020992551454699225833233717560195944702336541398640375686 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (500+x)) (300+x)) 100 = 12938676457482886791316389709648370128324344928529318431275620401 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (500+x)) (400+x)) 100 = 1979821075505396088357927646889661502743968892549143107485379050 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (1000+x)) 100 = 239414642269577582868812608791125906584626971352475344430752477 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (1000+x)) (100+x)) 100 = 22743786852046858738541236238222410284461627336209479004484629 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (1000+x)) (200+x)) 100 = 1690046370210566518157889069237994142764546535086700503181804 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (1000+x)) (300+x)) 100 = 98171646940164727737266685012288375944935819834776062764061 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (1000+x)) (400+x)) 100 = 4456671247964887845391335906862201052358835784178880040223 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (1500+x)) 100 = 158081745072935995335304541048269643861755159274659378062 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (1500+x)) (100+x)) 100 = 4380403111381406310895033935957555275100641476666735272 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (1500+x)) (200+x)) 100 = 94803737892965444618671996741474257576291264307704305 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (1500+x)) (300+x)) 100 = 1602274889032946583026353950685773592285435220150948 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 43 1129863074514710272 34 712 (fun _ => (665,72782577330947227648))) (1500+x)) (400+x)) 100 = 21143343062117331297361094512107642351434543237208 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsSmoothOrders.coarse43_29_34
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsSmoothOrders.coarse42_29_33
private theorem trial0 : blockTotal (blockTerm 42 82473464912770514944 665) 133 = 2442132443931323723731076930738 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 42 82473464912770514944 665) (133+x)) 133 = 39792352699478219570031676777039 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 42 82473464912770514944 665) (266+x)) 133 = 416733963824310547052016312970106 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 42 82473464912770514944 665) (399+x)) 133 = 2421698330830949029744627151493782 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 42 82473464912770514944 665) (532+x)) 133 = 3128372894754888962854940399209479 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (0+x)) 100 = 69880846737460847345690699937069546589854048358189868735744 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (0+x)) (100+x)) 100 = 983300788827643925193457030270116252018075901905367303907097 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (0+x)) (200+x)) 100 = 11017035344600767089188929806822014163354450466663190289549662 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (0+x)) (300+x)) 100 = 99527527410466501659606277684249370309535343597776166916398331 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (0+x)) (400+x)) 100 = 743059575898137099654034863288545971343240909221796520491562910 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (500+x)) 100 = 4861750076652447714359243371740563640976232539047595220460723456 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (500+x)) (100+x)) 100 = 34719916668517557514505150504768305873297840492177823707071796130 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (500+x)) (200+x)) 100 = 69963904985029442372509816871470480603926736572524500868704260119 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (500+x)) (300+x)) 100 = 15156894793476605240724322228434199452421987167894664904514180469 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (500+x)) (400+x)) 100 = 2433428991400167823521710561157894266330659425958147759291782301 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (1000+x)) 100 = 308914400312346063858278136950857733940607666360302021878216962 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (1000+x)) (100+x)) 100 = 30821766679526689600640865181894428651048182245965802469126549 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (1000+x)) (200+x)) 100 = 2405844618705790647104153860562383724173165552790118591035737 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (1000+x)) (300+x)) 100 = 146810154605231950848442127460068563442638722373202913648874 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (1000+x)) (400+x)) 100 = 7001655650533664895310372542658760203187412127172852916611 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (1500+x)) 100 = 260921270024957104647231138476072457753118240274397395379 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (1500+x)) (100+x)) 100 = 7596197908977373042917473965429209860904547205216610127 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (1500+x)) (200+x)) 100 = 172734174499987136872257780252180738509202418292799761 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (1500+x)) (300+x)) 100 = 3067438969629653780765421618594993901973132721096781 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 42 1199038364791121152 33 713 (fun _ => (665,82473464912770514944))) (1500+x)) (400+x)) 100 = 42531761436416169984801980873488031305282948489323 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsSmoothOrders.coarse42_29_33
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsSmoothPack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries_Packs {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def coarse42_34_39 : Quote := ⟨42,34,39,991512493961888512,319267459552551793,738,338,78,62644544853529616384⟩
theorem coarse42_34_39_ok : Good coarse42_34_39 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Packs (q:=coarse42_34_39) (h:=690) (by decide +kernel) Acc.RowsSmoothOrders.coarse42_34_39.trialOK_here Acc.RowsSmoothOrders.coarse42_34_39.pricing⟩

def coarse42_32_39 : Quote := ⟨42,32,39,968454063869751552,305799831497210149,733,338,77,62644544853529616384⟩
theorem coarse42_32_39_ok : Good coarse42_32_39 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Packs (q:=coarse42_32_39) (h:=685) (by decide +kernel) Acc.RowsSmoothOrders.coarse42_32_39.trialOK_here Acc.RowsSmoothOrders.coarse42_32_39.pricing⟩

def coarse42_31_39 : Quote := ⟨42,31,39,945395633777614592,301704164090556438,728,340,76,65856399350145826816⟩
theorem coarse42_31_39_ok : Good coarse42_31_39 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Packs (q:=coarse42_31_39) (h:=680) (by decide +kernel) Acc.RowsSmoothOrders.coarse42_31_39.trialOK_here Acc.RowsSmoothOrders.coarse42_31_39.pricing⟩

def coarse43_30_32 : Quote := ⟨43,30,32,1222096794883258112,288135169320883125,707,351,72,86701969880810192896⟩
theorem coarse43_30_32_ok : Good coarse43_30_32 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Packs (q:=coarse43_30_32) (h:=660) (by decide +kernel) Acc.RowsSmoothOrders.coarse43_30_32.trialOK_here Acc.RowsSmoothOrders.coarse43_30_32.pricing⟩

def coarse43_29_34 : Quote := ⟨43,29,34,1129863074514710272,274595621269768237,712,344,73,72782577330947227648⟩
theorem coarse43_29_34_ok : Good coarse43_29_34 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Packs (q:=coarse43_29_34) (h:=665) (by decide +kernel) Acc.RowsSmoothOrders.coarse43_29_34.trialOK_here Acc.RowsSmoothOrders.coarse43_29_34.pricing⟩

def coarse42_29_33 : Quote := ⟨42,29,33,1199038364791121152,295919207192870072,713,349,73,82473464912770514944⟩
theorem coarse42_29_33_ok : Good coarse42_29_33 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Packs (q:=coarse42_29_33) (h:=665) (by decide +kernel) Acc.RowsSmoothOrders.coarse42_29_33.trialOK_here Acc.RowsSmoothOrders.coarse42_29_33.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsSmoothPack

/- Zone29 -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsLowerPack RowsNorthPack RowsSmoothPack
set_option maxHeartbeats 130000000
set_option maxRecDepth 65000
set_option Elab.async false
set_option autoImplicit false

private def run29x0 : List Strip :=
   [⟨⟨52,30,5600,152,2858,2128,608,0⟩, 54, 141,
      [⟨coarse43_29_34, coarse43_29_34_ok, 14050⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 15525⟩]⟩,
    ⟨⟨55,30,11600,25,1380,725,475,8605⟩, 57, 137,
      [⟨coarse43_29_34, coarse43_29_34_ok, 14050⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 15525⟩]⟩,
    ⟨⟨58,30,12000,28,1334,840,560,20784⟩, 61, 132,
      [⟨coarse43_29_34, coarse43_29_34_ok, 13625⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 14600⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 15525⟩]⟩,
    ⟨⟨62,30,11600,36,1380,1044,684,6614⟩, 65, 127,
      [⟨coarse43_29_34, coarse43_29_34_ok, 13500⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 14475⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 15525⟩]⟩,
    ⟨⟨66,30,12400,38,1291,1178,798,33157⟩, 69, 119,
      [⟨coarse43_29_34, coarse43_29_34_ok, 13100⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 13475⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 14450⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 15525⟩]⟩,
    ⟨⟨70,30,12400,44,1291,1364,924,28997⟩, 72, 115,
      [⟨coarse43_29_34, coarse43_29_34_ok, 13175⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 14000⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 15525⟩]⟩,
    ⟨⟨73,30,12800,46,1250,1472,1012,48691⟩, 75, 112,
      [⟨coarse43_29_34, coarse43_29_34_ok, 12925⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 13275⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 14125⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 15525⟩]⟩,
    ⟨⟨76,30,13200,48,1213,1584,1104,74478⟩, 77, 109,
      [⟨coarse43_29_34, coarse43_29_34_ok, 12950⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 13525⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 14875⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 15525⟩]⟩,
    ⟨⟨78,30,13200,51,1213,1683,1173,70077⟩, 79, 109,
      [⟨coarse43_29_34, coarse43_29_34_ok, 12875⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 13275⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 14200⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 15525⟩]⟩,
    ⟨⟨80,30,12800,57,1250,1824,1254,39496⟩, 81, 109,
      [⟨coarse43_29_34, coarse43_29_34_ok, 12800⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 13050⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 13575⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 14725⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 15525⟩]⟩,
    ⟨⟨82,30,13200,57,1213,1881,1311,62410⟩, 82, 109,
      [⟨coarse43_29_34, coarse43_29_34_ok, 12950⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 13500⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 14700⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 15525⟩]⟩,
    ⟨⟨83,30,14000,53,1143,1855,1325,140793⟩, 83, 109,
      [⟨coarse43_29_34, coarse43_29_34_ok, 12825⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 13100⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 13675⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 14900⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 15525⟩]⟩,
    ⟨⟨84,30,13200,60,1213,1980,1380,59031⟩, 84, 110,
      [⟨coarse43_29_34, coarse43_29_34_ok, 12850⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 13100⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 13625⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 14700⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 15525⟩]⟩,
    ⟨⟨85,30,12800,65,1250,2080,1430,34526⟩, 86, 111,
      [⟨trial44_29_30, trial44_29_30_ok, 13125⟩,
      ⟨trial44_29_30, trial44_29_30_ok, 14000⟩,
      ⟨trial44_29_30, trial44_29_30_ok, 15525⟩]⟩,
    ⟨⟨87,30,13200,65,1213,2145,1495,54536⟩, 88, 113,
      [⟨trial44_29_30, trial44_29_30_ok, 13150⟩,
      ⟨trial44_29_30, trial44_29_30_ok, 13950⟩,
      ⟨trial44_29_30, trial44_29_30_ok, 15525⟩]⟩,
    ⟨⟨89,30,13200,68,1213,2244,1564,51835⟩, 91, 114,
      [⟨brief46_34_36, brief46_34_36_ok, 12925⟩,
      ⟨brief46_34_36, brief46_34_36_ok, 13100⟩,
      ⟨brief46_34_36, brief46_34_36_ok, 13425⟩,
      ⟨brief46_34_36, brief46_34_36_ok, 14000⟩,
      ⟨trial44_29_30, trial44_29_30_ok, 15225⟩,
      ⟨trial44_29_30, trial44_29_30_ok, 15525⟩]⟩,
    ⟨⟨92,30,14000,66,1143,2310,1650,110297⟩, 93, 116,
      [⟨lower47_33, lower47_33_ok, 14050⟩,
      ⟨brief47_31_24, brief47_31_24_ok, 15525⟩]⟩,
    ⟨⟨94,30,14000,69,1143,2415,1725,104945⟩, 101, 118,
      [⟨lower48_30, lower48_30_ok, 13725⟩,
      ⟨lower48_30, lower48_30_ok, 15525⟩]⟩,
    ⟨⟨102,30,14800,73,1082,2701,1971,168520⟩, 112, 124,
      [⟨lower51_29, lower51_29_ok, 15525⟩]⟩,
    ⟨⟨113,30,16000,75,1000,3000,2250,294551⟩, 123, 134,
      [⟨high991, high991_ok, 15525⟩]⟩,
    ⟨⟨124,30,16400,81,976,3321,2511,296929⟩, 145, 143,
      [⟨lower60_30, lower60_30_ok, 15525⟩]⟩,
    ⟨⟨146,30,17600,90,910,3960,3060,369286⟩, 165, 162,
      [⟨trial70_31_18, trial70_31_18_ok, 15525⟩]⟩]

private theorem run29x0_ok : Schedule 6400 43 29 0 4 52 run29x0 := by decide +kernel

theorem closed29x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 29 6400 43)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run29x0_ok h.hd


private def run29x5 : List Strip :=
   [⟨⟨52,30,10800,23,1482,621,391,137⟩, 57, 137,
      [⟨coarse42_31_39, coarse42_31_39_ok, 15425⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 17275⟩]⟩,
    ⟨⟨58,30,12000,28,1334,840,560,20784⟩, 62, 131,
      [⟨coarse42_31_39, coarse42_31_39_ok, 15500⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 17275⟩]⟩,
    ⟨⟨63,30,12000,35,1334,1050,700,17223⟩, 66, 126,
      [⟨coarse42_31_39, coarse42_31_39_ok, 15325⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 17275⟩]⟩,
    ⟨⟨67,30,11200,47,1429,1316,846,1322⟩, 69, 119,
      [⟨coarse42_29_33, coarse42_29_33_ok, 15225⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 17275⟩]⟩,
    ⟨⟨70,30,12400,44,1291,1364,924,28997⟩, 73, 114,
      [⟨coarse42_29_33, coarse42_29_33_ok, 14525⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 15600⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 17275⟩]⟩,
    ⟨⟨74,30,12400,50,1291,1550,1050,25585⟩, 76, 110,
      [⟨coarse42_29_33, coarse42_29_33_ok, 14400⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 15375⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 17275⟩]⟩,
    ⟨⟨77,30,12400,55,1291,1705,1155,23431⟩, 79, 109,
      [⟨coarse42_29_33, coarse42_29_33_ok, 14150⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 14575⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 15500⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 17275⟩]⟩,
    ⟨⟨80,30,12800,57,1250,1824,1254,39496⟩, 81, 109,
      [⟨coarse42_29_33, coarse42_29_33_ok, 14275⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 14975⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 16425⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 17275⟩]⟩,
    ⟨⟨82,30,13200,57,1213,1881,1311,62410⟩, 83, 109,
      [⟨coarse42_29_33, coarse42_29_33_ok, 14050⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 14250⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 14650⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 15425⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 17025⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 17275⟩]⟩,
    ⟨⟨84,30,13200,60,1213,1980,1380,59031⟩, 84, 109,
      [⟨coarse42_29_33, coarse42_29_33_ok, 14150⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 14525⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 15275⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 16775⟩,
      ⟨coarse42_29_33, coarse42_29_33_ok, 17275⟩]⟩,
    ⟨⟨85,30,12800,65,1250,2080,1430,34526⟩, 88, 109,
      [⟨coarse43_29_34, coarse43_29_34_ok, 14175⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 14600⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 15400⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 16900⟩,
      ⟨coarse43_29_34, coarse43_29_34_ok, 17275⟩]⟩,
    ⟨⟨89,30,13200,68,1213,2244,1564,51835⟩, 92, 109,
      [⟨trial44_29_30, trial44_29_30_ok, 14750⟩,
      ⟨trial44_29_30, trial44_29_30_ok, 16475⟩,
      ⟨trial44_29_30, trial44_29_30_ok, 17275⟩]⟩,
    ⟨⟨93,30,13600,71,1177,2414,1704,72880⟩, 96, 109,
      [⟨trial44_29_30, trial44_29_30_ok, 14250⟩,
      ⟨trial44_29_30, trial44_29_30_ok, 14825⟩,
      ⟨trial44_29_30, trial44_29_30_ok, 15925⟩,
      ⟨trial44_29_30, trial44_29_30_ok, 17275⟩]⟩,
    ⟨⟨97,30,14400,70,1112,2520,1820,138265⟩, 102, 110,
      [⟨brief47_31_24, brief47_31_24_ok, 14975⟩,
      ⟨brief47_31_24, brief47_31_24_ok, 17275⟩]⟩,
    ⟨⟨103,30,15200,71,1053,2698,1988,219949⟩, 114, 115,
      [⟨lower49_30, lower49_30_ok, 15075⟩,
      ⟨lower49_30, lower49_30_ok, 17275⟩]⟩,
    ⟨⟨115,30,16400,74,976,3034,2294,355477⟩, 126, 126,
      [⟨high991, high991_ok, 17275⟩]⟩,
    ⟨⟨127,30,16800,81,953,3402,2592,347342⟩, 144, 137,
      [⟨lower60_30, lower60_30_ok, 17275⟩]⟩,
    ⟨⟨145,30,17200,92,931,3956,3036,311310⟩, 165, 154,
      [⟨lower65_30, lower65_30_ok, 17275⟩]⟩]

private theorem run29x5_ok : Schedule 8800 42 29 5 11 52 run29x5 := by decide +kernel

theorem closed29x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 29 8800 42)
    (hs : 5 ≤ s) (hS : s ≤ 11) : False :=
  schedule_sound hp h hs hS run29x5_ok h.hd


private def run30x0 : List Strip :=
   [⟨⟨52,31,5200,193,3077,2509,579,0⟩, 54, 141,
      [⟨coarse42_31_39, coarse42_31_39_ok, 14050⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15475⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 15525⟩]⟩,
    ⟨⟨55,31,5600,168,2858,2352,672,0⟩, 58, 136,
      [⟨coarse42_31_39, coarse42_31_39_ok, 13625⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14225⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15525⟩]⟩,
    ⟨⟨59,31,6000,176,2667,2640,880,0⟩, 62, 131,
      [⟨coarse42_31_39, coarse42_31_39_ok, 13550⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14225⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 15525⟩]⟩,
    ⟨⟨63,31,6400,166,2500,2656,996,0⟩, 65, 127,
      [⟨coarse42_31_39, coarse42_31_39_ok, 13425⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 14025⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 15525⟩]⟩,
    ⟨⟨66,31,10000,50,1600,1250,750,2134⟩, 68, 123,
      [⟨coarse43_30_32, coarse43_30_32_ok, 13200⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 13625⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 14800⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 15525⟩]⟩,
    ⟨⟨69,31,11200,46,1429,1288,828,34804⟩, 71, 117,
      [⟨coarse43_30_32, coarse43_30_32_ok, 12950⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 13100⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 13475⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 14500⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 15525⟩]⟩,
    ⟨⟨72,31,10800,55,1482,1485,935,15663⟩, 73, 114,
      [⟨coarse43_30_32, coarse43_30_32_ok, 13100⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 13825⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 15525⟩]⟩,
    ⟨⟨74,31,11600,52,1380,1508,988,53152⟩, 75, 112,
      [⟨coarse43_30_32, coarse43_30_32_ok, 13025⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 13650⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 15325⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 15525⟩]⟩,
    ⟨⟨76,31,11200,59,1429,1652,1062,28155⟩, 77, 109,
      [⟨coarse43_30_32, coarse43_30_32_ok, 12775⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 12975⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 13450⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 14675⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 15525⟩]⟩,
    ⟨⟨78,31,10800,68,1482,1836,1156,13220⟩, 79, 109,
      [⟨coarse43_30_32, coarse43_30_32_ok, 12750⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 12875⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 13175⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 13925⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 15525⟩]⟩,
    ⟨⟨80,31,11600,63,1380,1827,1197,44691⟩, 81, 109,
      [⟨coarse43_30_32, coarse43_30_32_ok, 12725⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 12775⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 12900⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 13175⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 13850⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 15475⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 15525⟩]⟩,
    ⟨⟨82,31,12000,63,1334,1890,1260,68952⟩, 83, 111,
      [⟨coarse43_30_32, coarse43_30_32_ok, 12775⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 12825⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 12950⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 13225⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 13850⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 15325⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 15525⟩]⟩,
    ⟨⟨84,31,11600,71,1380,2059,1349,40161⟩, 86, 112,
      [⟨trial44_30_30, trial44_30_30_ok, 13075⟩,
      ⟨trial44_30_30, trial44_30_30_ok, 13800⟩,
      ⟨trial44_30_30, trial44_30_30_ok, 15525⟩]⟩,
    ⟨⟨87,31,12400,68,1291,2108,1428,92256⟩, 88, 114,
      [⟨trial44_30_30, trial44_30_30_ok, 13350⟩,
      ⟨trial44_30_30, trial44_30_30_ok, 14600⟩,
      ⟨trial44_30_30, trial44_30_30_ok, 15525⟩]⟩,
    ⟨⟨89,31,11600,82,1380,2378,1558,35364⟩, 92, 116,
      [⟨brief46_34_36, brief46_34_36_ok, 13425⟩,
      ⟨brief46_34_36, brief46_34_36_ok, 14475⟩,
      ⟨brief46_34_36, brief46_34_36_ok, 15525⟩]⟩,
    ⟨⟨93,31,12800,75,1250,2400,1650,115496⟩, 103, 119,
      [⟨lower48_30, lower48_30_ok, 13725⟩,
      ⟨lower48_30, lower48_30_ok, 15525⟩]⟩,
    ⟨⟨104,31,14000,81,1143,2835,2025,224683⟩, 121, 128,
      [⟨lower51_30, lower51_30_ok, 13975⟩,
      ⟨lower51_30, lower51_30_ok, 15525⟩]⟩,
    ⟨⟨122,31,15600,85,1026,3315,2465,392574⟩, 143, 143,
      [⟨lower60_30, lower60_30_ok, 15525⟩]⟩,
    ⟨⟨144,31,16800,94,953,3948,3008,465529⟩, 165, 162,
      [⟨lower65_30, lower65_30_ok, 15525⟩]⟩]

private theorem run30x0_ok : Schedule 6400 43 30 0 4 52 run30x0 := by decide +kernel

theorem closed30x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 30 6400 43)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run30x0_ok h.hd


private def run30x5 : List Strip :=
   [⟨⟨52,31,5200,193,3077,2509,579,0⟩, 58, 136,
      [⟨coarse42_31_39, coarse42_31_39_ok, 15425⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 17275⟩]⟩,
    ⟨⟨59,31,6000,176,2667,2640,880,0⟩, 64, 128,
      [⟨coarse42_31_39, coarse42_31_39_ok, 15525⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 17275⟩]⟩,
    ⟨⟨65,31,10000,48,1600,1200,720,2197⟩, 69, 119,
      [⟨coarse42_31_39, coarse42_31_39_ok, 15150⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 17275⟩]⟩,
    ⟨⟨70,31,11600,45,1380,1305,855,60314⟩, 74, 113,
      [⟨coarse42_31_39, coarse42_31_39_ok, 14525⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15525⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 17275⟩]⟩,
    ⟨⟨75,31,11200,57,1429,1596,1026,28958⟩, 78, 109,
      [⟨coarse42_31_39, coarse42_31_39_ok, 14225⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14750⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15775⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 17275⟩]⟩,
    ⟨⟨79,31,11600,61,1380,1769,1159,45933⟩, 81, 109,
      [⟨coarse42_31_39, coarse42_31_39_ok, 14150⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14500⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15150⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 16325⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 17275⟩]⟩,
    ⟨⟨82,31,12000,63,1334,1890,1260,68952⟩, 83, 109,
      [⟨coarse42_31_39, coarse42_31_39_ok, 14150⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14475⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15050⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 16050⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 17275⟩]⟩,
    ⟨⟨84,31,11600,71,1380,2059,1349,40161⟩, 84, 109,
      [⟨coarse42_31_39, coarse42_31_39_ok, 14175⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14550⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15175⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 16225⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 17275⟩]⟩,
    ⟨⟨85,31,12800,61,1250,1952,1342,141960⟩, 88, 109,
      [⟨coarse43_30_32, coarse43_30_32_ok, 14475⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 15600⟩,
      ⟨coarse43_30_32, coarse43_30_32_ok, 17275⟩]⟩,
    ⟨⟨89,31,11600,82,1380,2378,1558,35364⟩, 92, 109,
      [⟨trial44_30_30, trial44_30_30_ok, 15025⟩,
      ⟨trial44_30_30, trial44_30_30_ok, 17275⟩]⟩,
    ⟨⟨93,31,12800,75,1250,2400,1650,115496⟩, 96, 109,
      [⟨trial44_30_30, trial44_30_30_ok, 14575⟩,
      ⟨trial44_30_30, trial44_30_30_ok, 15825⟩,
      ⟨trial44_30_30, trial44_30_30_ok, 17275⟩]⟩,
    ⟨⟨97,31,12400,88,1291,2728,1848,72395⟩, 105, 112,
      [⟨brief47_31_24, brief47_31_24_ok, 15000⟩,
      ⟨brief47_31_24, brief47_31_24_ok, 17275⟩]⟩,
    ⟨⟨106,31,14000,83,1143,2905,2075,215028⟩, 125, 120,
      [⟨lower51_30, lower51_30_ok, 15325⟩,
      ⟨lower51_30, lower51_30_ok, 17275⟩]⟩,
    ⟨⟨126,31,15600,88,1026,3432,2552,364208⟩, 143, 138,
      [⟨lower60_30, lower60_30_ok, 17275⟩]⟩,
    ⟨⟨144,31,16400,97,976,3977,3007,391387⟩, 165, 154,
      [⟨lower65_30, lower65_30_ok, 17275⟩]⟩]

private theorem run30x5_ok : Schedule 8800 42 30 5 11 52 run30x5 := by decide +kernel

theorem closed30x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 30 8800 42)
    (hs : 5 ≤ s) (hS : s ≤ 11) : False :=
  schedule_sound hp h hs hS run30x5_ok h.hd

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
end

/- Zone31 -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsLowerPack RowsNorthPack RowsSmoothPack
set_option maxHeartbeats 130000000
set_option maxRecDepth 65000
set_option Elab.async false
set_option autoImplicit false

private def run31x0 : List Strip :=
   [⟨⟨52,32,7600,29,2106,551,261,0⟩, 53, 142,
      [⟨coarse42_31_39, coarse42_31_39_ok, 14600⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15525⟩]⟩,
    ⟨⟨54,32,5200,193,3077,2509,579,0⟩, 57, 137,
      [⟨coarse42_31_39, coarse42_31_39_ok, 14175⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15525⟩]⟩,
    ⟨⟨58,32,5600,193,2858,2702,772,0⟩, 61, 132,
      [⟨coarse42_31_39, coarse42_31_39_ok, 14100⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15525⟩]⟩,
    ⟨⟨62,32,6000,193,2667,2895,965,0⟩, 65, 127,
      [⟨coarse42_31_39, coarse42_31_39_ok, 13925⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15525⟩]⟩,
    ⟨⟨66,32,6400,179,2500,2864,1074,0⟩, 68, 123,
      [⟨coarse42_31_39, coarse42_31_39_ok, 13800⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15525⟩]⟩,
    ⟨⟨69,32,6800,164,2353,2788,1148,0⟩, 71, 117,
      [⟨coarse42_31_39, coarse42_31_39_ok, 13375⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14400⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15525⟩]⟩,
    ⟨⟨72,32,7200,153,2223,2754,1224,0⟩, 74, 113,
      [⟨coarse42_31_39, coarse42_31_39_ok, 13050⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 13525⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14525⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15525⟩]⟩,
    ⟨⟨75,32,7600,144,2106,2736,1296,0⟩, 76, 110,
      [⟨coarse42_31_39, coarse42_31_39_ok, 12975⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 13475⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14500⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15525⟩]⟩,
    ⟨⟨77,32,10400,65,1539,1690,1040,54522⟩, 78, 109,
      [⟨coarse42_31_39, coarse42_31_39_ok, 12825⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 13100⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 13650⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14825⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15525⟩]⟩,
    ⟨⟨79,32,10000,76,1600,1900,1140,29923⟩, 80, 110,
      [⟨coarse42_31_39, coarse42_31_39_ok, 12775⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 12875⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 13075⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 13450⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14225⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15525⟩]⟩,
    ⟨⟨81,32,10800,69,1482,1863,1173,77800⟩, 81, 112,
      [⟨coarse42_31_39, coarse42_31_39_ok, 13000⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 13425⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14300⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15525⟩]⟩,
    ⟨⟨82,32,10400,77,1539,2002,1232,47534⟩, 82, 112,
      [⟨coarse42_31_39, coarse42_31_39_ok, 12925⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 13200⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 13725⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14750⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15525⟩]⟩,
    ⟨⟨83,32,10400,80,1539,2080,1280,46338⟩, 84, 113,
      [⟨trial44_31_30, trial44_31_30_ok, 13625⟩,
      ⟨trial44_31_30, trial44_31_30_ok, 15525⟩]⟩,
    ⟨⟨85,32,10400,85,1539,2210,1360,43985⟩, 87, 115,
      [⟨trial44_31_30, trial44_31_30_ok, 13300⟩,
      ⟨trial44_31_30, trial44_31_30_ok, 14425⟩,
      ⟨trial44_31_30, trial44_31_30_ok, 15525⟩]⟩,
    ⟨⟨88,32,10800,86,1482,2322,1462,64862⟩, 92, 117,
      [⟨brief46_34_36, brief46_34_36_ok, 14000⟩,
      ⟨brief46_34_36, brief46_34_36_ok, 15525⟩]⟩,
    ⟨⟨93,32,11200,92,1429,2576,1656,86214⟩, 105, 121,
      [⟨lower48_31, lower48_31_ok, 13850⟩,
      ⟨lower48_31, lower48_31_ok, 15525⟩]⟩,
    ⟨⟨106,32,13200,90,1213,2970,2070,288519⟩, 120, 131,
      [⟨lower52_33, lower52_33_ok, 15525⟩]⟩,
    ⟨⟨121,32,14400,94,1112,3384,2444,410540⟩, 142, 143,
      [⟨high596, high596_ok, 15525⟩]⟩,
    ⟨⟨143,32,16000,100,1000,4000,3000,568458⟩, 164, 162,
      [⟨high646, high646_ok, 15525⟩]⟩]

private theorem run31x0_ok : Schedule 6400 42 31 0 4 52 run31x0 := by decide +kernel

theorem closed31x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 31 6400 42)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run31x0_ok h.hd


private def run31x5 : List Strip :=
   [⟨⟨52,32,7600,29,2106,551,261,0⟩, 58, 136,
      [⟨coarse42_31_39, coarse42_31_39_ok, 15825⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 17275⟩]⟩,
    ⟨⟨59,32,9200,35,1740,805,455,12493⟩, 67, 125,
      [⟨coarse42_31_39, coarse42_31_39_ok, 14675⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15425⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 17275⟩]⟩,
    ⟨⟨68,32,9600,53,1667,1272,742,21340⟩, 74, 113,
      [⟨coarse42_31_39, coarse42_31_39_ok, 14550⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15675⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 17275⟩]⟩,
    ⟨⟨75,32,10800,56,1482,1512,952,92310⟩, 80, 109,
      [⟨coarse42_31_39, coarse42_31_39_ok, 14200⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14675⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15625⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 17275⟩]⟩,
    ⟨⟨81,32,10800,69,1482,1863,1173,77800⟩, 84, 109,
      [⟨coarse42_31_39, coarse42_31_39_ok, 14250⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14825⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15875⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 17275⟩]⟩,
    ⟨⟨85,32,11600,68,1380,1972,1292,151122⟩, 87, 109,
      [⟨coarse42_31_39, coarse42_31_39_ok, 14050⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14225⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 14525⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15025⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 15900⟩,
      ⟨coarse42_31_39, coarse42_31_39_ok, 17275⟩]⟩,
    ⟨⟨88,32,10800,86,1482,2322,1462,64862⟩, 94, 109,
      [⟨trial44_31_30, trial44_31_30_ok, 14350⟩,
      ⟨trial44_31_30, trial44_31_30_ok, 15225⟩,
      ⟨trial44_31_30, trial44_31_30_ok, 17200⟩,
      ⟨trial44_31_30, trial44_31_30_ok, 17275⟩]⟩,
    ⟨⟨95,32,12000,84,1334,2520,1680,162987⟩, 106, 112,
      [⟨brief47_31_24, brief47_31_24_ok, 15075⟩,
      ⟨brief47_31_24, brief47_31_24_ok, 17275⟩]⟩,
    ⟨⟨107,32,13200,91,1213,3003,2093,282409⟩, 122, 122,
      [⟨lower52_33, lower52_33_ok, 17275⟩]⟩,
    ⟨⟨123,32,14400,96,1112,3456,2496,395460⟩, 143, 136,
      [⟨high596, high596_ok, 17275⟩]⟩,
    ⟨⟨144,32,15600,104,1026,4056,3016,475785⟩, 165, 156,
      [⟨high646, high646_ok, 17275⟩]⟩]

private theorem run31x5_ok : Schedule 8800 42 31 5 11 52 run31x5 := by decide +kernel

theorem closed31x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 31 8800 42)
    (hs : 5 ≤ s) (hS : s ≤ 11) : False :=
  schedule_sound hp h hs hS run31x5_ok h.hd


private def run32x0 : List Strip :=
   [⟨⟨52,33,4800,137,3334,1644,274,0⟩, 55, 140,
      [⟨coarse42_32_39, coarse42_32_39_ok, 13625⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 14000⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15050⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15525⟩]⟩,
    ⟨⟨56,33,5200,151,3077,1963,453,0⟩, 59, 135,
      [⟨coarse42_32_39, coarse42_32_39_ok, 13725⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 14725⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15525⟩]⟩,
    ⟨⟨60,33,5600,161,2858,2254,644,0⟩, 63, 130,
      [⟨coarse42_32_39, coarse42_32_39_ok, 13750⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15100⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15525⟩]⟩,
    ⟨⟨64,33,6000,169,2667,2535,845,0⟩, 67, 125,
      [⟨coarse42_32_39, coarse42_32_39_ok, 13675⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15075⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15525⟩]⟩,
    ⟨⟨68,33,6400,176,2500,2816,1056,0⟩, 71, 117,
      [⟨coarse42_32_39, coarse42_32_39_ok, 13350⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 14350⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15525⟩]⟩,
    ⟨⟨72,33,6800,175,2353,2975,1225,25⟩, 74, 113,
      [⟨coarse42_32_39, coarse42_32_39_ok, 13325⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 14475⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15525⟩]⟩,
    ⟨⟨75,33,7200,160,2223,2880,1280,705⟩, 77, 109,
      [⟨coarse42_32_39, coarse42_32_39_ok, 12925⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 13375⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 14325⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15525⟩]⟩,
    ⟨⟨78,33,7600,149,2106,2831,1341,3125⟩, 80, 111,
      [⟨coarse42_32_39, coarse42_32_39_ok, 12800⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 12900⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 13100⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 13475⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 14225⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15525⟩]⟩,
    ⟨⟨81,33,8000,142,2000,2840,1420,8106⟩, 82, 113,
      [⟨coarse42_32_39, coarse42_32_39_ok, 12975⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 13300⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 13925⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15125⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15525⟩]⟩,
    ⟨⟨83,33,8400,130,1905,2730,1430,16677⟩, 84, 115,
      [⟨coarse42_32_39, coarse42_32_39_ok, 12875⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 12925⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 13025⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 13200⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 13525⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 14100⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15175⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15525⟩]⟩,
    ⟨⟨85,33,9200,106,1740,2438,1378,49181⟩, 85, 116,
      [⟨coarse42_32_39, coarse42_32_39_ok, 13025⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 13300⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 13825⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 14800⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15525⟩]⟩,
    ⟨⟨86,33,8800,127,1819,2794,1524,28690⟩, 86, 117,
      [⟨coarse42_32_39, coarse42_32_39_ok, 12975⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 13100⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 13325⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 13750⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 14500⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15525⟩]⟩,
    ⟨⟨87,33,9200,115,1740,2645,1495,46789⟩, 92, 118,
      [⟨brief46_34_36, brief46_34_36_ok, 14550⟩,
      ⟨brief46_34_36, brief46_34_36_ok, 15525⟩]⟩,
    ⟨⟨93,33,10000,113,1600,2825,1695,93230⟩, 101, 122,
      [⟨lower48_33, lower48_33_ok, 15525⟩]⟩,
    ⟨⟨102,33,11600,101,1380,2929,1919,254971⟩, 119, 129,
      [⟨lower52_33, lower52_33_ok, 15525⟩]⟩,
    ⟨⟨120,33,14000,97,1143,3395,2425,618446⟩, 141, 144,
      [⟨high596, high596_ok, 15525⟩]⟩,
    ⟨⟨142,33,15200,106,1053,4028,2968,684187⟩, 163, 162,
      [⟨high646, high646_ok, 15525⟩]⟩]

private theorem run32x0_ok : Schedule 6400 42 32 0 4 52 run32x0 := by decide +kernel

theorem closed32x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 32 6400 42)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run32x0_ok h.hd


private def run32x5 : List Strip :=
   [⟨⟨52,33,6800,27,2353,459,189,46⟩, 56, 138,
      [⟨coarse42_32_39, coarse42_32_39_ok, 16600⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 22775⟩]⟩,
    ⟨⟨57,33,5200,193,3077,2509,579,0⟩, 64, 128,
      [⟨coarse42_32_39, coarse42_32_39_ok, 15275⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 17450⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 22775⟩]⟩,
    ⟨⟨65,33,6000,193,2667,2895,965,0⟩, 71, 117,
      [⟨coarse42_32_39, coarse42_32_39_ok, 15100⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 17325⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 22775⟩]⟩,
    ⟨⟨72,33,6800,175,2353,2975,1225,25⟩, 76, 110,
      [⟨coarse42_32_39, coarse42_32_39_ok, 15150⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 17725⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 22775⟩]⟩,
    ⟨⟨77,33,8400,97,1905,2037,1067,19482⟩, 81, 109,
      [⟨coarse42_32_39, coarse42_32_39_ok, 14500⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15625⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 17925⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 22775⟩]⟩,
    ⟨⟨82,33,9200,94,1740,2162,1222,53068⟩, 85, 109,
      [⟨coarse42_32_39, coarse42_32_39_ok, 14375⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15150⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 16600⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 19350⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 22775⟩]⟩,
    ⟨⟨86,33,9600,98,1667,2352,1372,74708⟩, 88, 109,
      [⟨coarse42_32_39, coarse42_32_39_ok, 14200⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 14625⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15350⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 16600⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 18775⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 22450⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 22775⟩]⟩,
    ⟨⟨89,33,10000,98,1600,2450,1470,102402⟩, 90, 109,
      [⟨coarse42_32_39, coarse42_32_39_ok, 14100⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 14350⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 14750⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15400⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 16475⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 18225⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 21000⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 22775⟩]⟩,
    ⟨⟨91,33,10000,105,1600,2625,1575,97671⟩, 91, 110,
      [⟨coarse42_32_39, coarse42_32_39_ok, 14150⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 14425⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 14875⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 15600⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 16725⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 18500⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 21150⟩,
      ⟨coarse42_32_39, coarse42_32_39_ok, 22775⟩]⟩,
    ⟨⟨92,33,10000,109,1600,2725,1635,95346⟩, 96, 111,
      [⟨brief46_34_36, brief46_34_36_ok, 16550⟩,
      ⟨brief46_32_21, brief46_32_21_ok, 22775⟩]⟩,
    ⟨⟨97,33,10800,105,1482,2835,1785,164526⟩, 112, 115,
      [⟨lower48_33, lower48_33_ok, 15150⟩,
      ⟨lower48_33, lower48_33_ok, 17550⟩,
      ⟨lower48_33, lower48_33_ok, 22775⟩]⟩,
    ⟨⟨113,33,13200,97,1213,3201,2231,490639⟩, 133, 129,
      [⟨high556, high556_ok, 17575⟩,
      ⟨high556, high556_ok, 22775⟩]⟩,
    ⟨⟨134,33,14000,111,1143,3885,2775,482235⟩, 153, 148,
      [⟨high646, high646_ok, 22775⟩]⟩,
    ⟨⟨154,33,15200,116,1053,4408,3248,571119⟩, 165, 166,
      [⟨high733, high733_ok, 22775⟩]⟩]

private theorem run32x5_ok : Schedule 8800 42 32 5 33 52 run32x5 := by decide +kernel

theorem closed32x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 32 8800 42)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run32x5_ok h.hd

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
end

/- Zone33 -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsLowerPack RowsNorthPack RowsSmoothPack
set_option maxHeartbeats 130000000
set_option maxRecDepth 65000
set_option Elab.async false
set_option autoImplicit false

private def run33x0 : List Strip :=
   [⟨⟨52,34,6000,24,2667,360,120,2431⟩, 53, 142,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13750⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14400⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨54,34,4800,116,3334,1392,232,0⟩, 55, 140,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13850⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14925⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨56,34,4800,193,3334,2316,386,0⟩, 58, 136,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13525⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 13925⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15000⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨59,34,5200,173,3077,2249,519,0⟩, 62, 131,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13375⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 13700⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14525⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨63,34,5600,190,2858,2660,760,118⟩, 66, 126,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13525⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14500⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨67,34,6000,193,2667,2895,965,1459⟩, 70, 118,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13250⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14000⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨71,34,6400,193,2500,3088,1158,5124⟩, 74, 113,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13000⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 13425⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14350⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨75,34,6800,185,2353,3145,1295,11739⟩, 77, 111,
      [⟨coarse42_34_39, coarse42_34_39_ok, 12975⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 13425⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14375⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨78,34,7200,168,2223,3024,1344,22297⟩, 79, 113,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13175⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 13950⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨80,34,7600,143,2106,2717,1287,37871⟩, 81, 114,
      [⟨coarse42_34_39, coarse42_34_39_ok, 12950⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 13200⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 13700⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14700⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨82,34,7600,163,2106,3097,1467,36027⟩, 83, 116,
      [⟨coarse42_34_39, coarse42_34_39_ok, 12925⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 13025⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 13200⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 13550⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14200⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15450⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨84,34,8000,146,2000,2920,1460,55959⟩, 84, 117,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13100⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 13475⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14175⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15500⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨85,34,8000,155,2000,3100,1550,54609⟩, 85, 118,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13075⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 13325⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 13800⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14700⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨86,34,8400,133,1905,2793,1463,81373⟩, 90, 119,
      [⟨brief46_34_36, brief46_34_36_ok, 15525⟩]⟩,
    ⟨⟨91,34,9200,122,1740,2806,1586,146761⟩, 100, 122,
      [⟨lower48_33, lower48_33_ok, 15525⟩]⟩,
    ⟨⟨101,34,10400,121,1539,3146,1936,270599⟩, 118, 130,
      [⟨lower52_33, lower52_33_ok, 15525⟩]⟩,
    ⟨⟨119,34,12800,109,1250,3488,2398,638919⟩, 140, 144,
      [⟨high596, high596_ok, 15525⟩]⟩,
    ⟨⟨141,34,14000,118,1143,4130,2950,704406⟩, 162, 163,
      [⟨high646, high646_ok, 15525⟩]⟩]

private theorem run33x0_ok : Schedule 6400 42 33 0 4 52 run33x0 := by decide +kernel

theorem closed33x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 33 6400 42)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run33x0_ok h.hd


private def run33x5 : List Strip :=
   [⟨⟨52,34,6000,24,2667,360,120,2431⟩, 58, 136,
      [⟨coarse42_34_39, coarse42_34_39_ok, 15075⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 16325⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 20125⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 22775⟩]⟩,
    ⟨⟨59,34,5200,173,3077,2249,519,0⟩, 66, 126,
      [⟨coarse42_34_39, coarse42_34_39_ok, 14825⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15925⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 18800⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 22775⟩]⟩,
    ⟨⟨67,34,6000,193,2667,2895,965,1459⟩, 74, 113,
      [⟨coarse42_34_39, coarse42_34_39_ok, 14425⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15250⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 17100⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 21525⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 22775⟩]⟩,
    ⟨⟨75,34,6800,185,2353,3145,1295,11739⟩, 80, 109,
      [⟨coarse42_34_39, coarse42_34_39_ok, 14425⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15375⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 17275⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 21275⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 22775⟩]⟩,
    ⟨⟨81,34,7600,155,2106,2945,1395,36949⟩, 85, 109,
      [⟨coarse42_34_39, coarse42_34_39_ok, 14100⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14350⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14825⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15675⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 17225⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 20100⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 22775⟩]⟩,
    ⟨⟨86,34,8400,133,1905,2793,1463,81373⟩, 88, 109,
      [⟨coarse42_34_39, coarse42_34_39_ok, 14100⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14350⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14800⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15550⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 16850⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 19100⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 22775⟩]⟩,
    ⟨⟨89,34,8800,130,1819,2860,1560,110094⟩, 90, 111,
      [⟨coarse42_34_39, coarse42_34_39_ok, 14100⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14250⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14525⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14975⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15700⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 16875⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 18800⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 21875⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 22775⟩]⟩,
    ⟨⟨91,34,9200,122,1740,2806,1586,146761⟩, 101, 112,
      [⟨brief46_34_36, brief46_34_36_ok, 15300⟩,
      ⟨brief46_34_36, brief46_34_36_ok, 17800⟩,
      ⟨brief46_34_36, brief46_34_36_ok, 22775⟩]⟩,
    ⟨⟨102,34,10800,113,1482,3051,1921,335646⟩, 123, 121,
      [⟨lower50_33, lower50_33_ok, 15700⟩,
      ⟨lower50_33, lower50_33_ok, 18950⟩,
      ⟨lower50_33, lower50_33_ok, 22775⟩]⟩,
    ⟨⟨124,34,13200,109,1213,3597,2507,688290⟩, 143, 140,
      [⟨high596, high596_ok, 22775⟩]⟩,
    ⟨⟨144,34,14000,121,1143,4235,3025,672493⟩, 165, 158,
      [⟨high646, high646_ok, 22225⟩,
      ⟨high646, high646_ok, 22775⟩]⟩]

private theorem run33x5_ok : Schedule 8800 42 33 5 33 52 run33x5 := by decide +kernel

theorem closed33x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 33 8800 42)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run33x5_ok h.hd


private def run34x0 : List Strip :=
   [⟨⟨52,35,4400,56,3637,616,56,462⟩, 53, 142,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13825⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14725⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨54,35,4400,193,3637,2123,193,425⟩, 55, 140,
      [⟨coarse42_34_39, coarse42_34_39_ok, 14200⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨56,35,4800,99,3334,1188,198,3195⟩, 57, 137,
      [⟨coarse42_34_39, coarse42_34_39_ok, 14025⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨58,35,4800,193,3334,2316,386,2964⟩, 61, 132,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13600⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14450⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨62,35,5200,193,3077,2509,579,8819⟩, 65, 127,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13675⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15075⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨66,35,5600,193,2858,2702,772,18496⟩, 69, 119,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13450⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14700⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨70,35,6000,193,2667,2895,965,32255⟩, 73, 114,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13275⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14350⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨74,35,6400,193,2500,3088,1158,50058⟩, 77, 112,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13175⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14075⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨78,35,6800,193,2353,3281,1351,71826⟩, 81, 115,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13225⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14000⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨82,35,7200,184,2223,3312,1472,97317⟩, 84, 118,
      [⟨coarse42_34_39, coarse42_34_39_ok, 13300⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14050⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15525⟩]⟩,
    ⟨⟨85,35,7600,172,2106,3268,1548,129604⟩, 99, 120,
      [⟨brief46_34_36, brief46_34_36_ok, 13350⟩,
      ⟨brief46_34_36, brief46_34_36_ok, 14125⟩,
      ⟨brief46_34_36, brief46_34_36_ok, 15525⟩]⟩,
    ⟨⟨100,35,9600,137,1667,3288,1918,360641⟩, 117, 131,
      [⟨high995, high995_ok, 15525⟩]⟩,
    ⟨⟨118,35,12400,113,1291,3503,2373,906127⟩, 139, 145,
      [⟨high596, high596_ok, 15525⟩]⟩,
    ⟨⟨140,35,13200,127,1213,4191,2921,833505⟩, 161, 163,
      [⟨high646, high646_ok, 15525⟩]⟩]

private theorem run34x0_ok : Schedule 6400 42 34 0 4 52 run34x0 := by decide +kernel

theorem closed34x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 34 6400 42)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run34x0_ok h.hd


private def run34x5 : List Strip :=
   [⟨⟨52,35,4400,56,3637,616,56,462⟩, 55, 140,
      [⟨coarse42_34_39, coarse42_34_39_ok, 16725⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 22775⟩]⟩,
    ⟨⟨56,35,5200,58,3077,754,174,10798⟩, 62, 131,
      [⟨coarse42_34_39, coarse42_34_39_ok, 15350⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 17825⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 22775⟩]⟩,
    ⟨⟨63,35,5600,114,2858,1596,456,20308⟩, 69, 119,
      [⟨coarse42_34_39, coarse42_34_39_ok, 15025⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 17200⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 22775⟩]⟩,
    ⟨⟨70,35,6000,193,2667,2895,965,32255⟩, 76, 110,
      [⟨coarse42_34_39, coarse42_34_39_ok, 14925⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 17125⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 22775⟩]⟩,
    ⟨⟨77,35,6800,176,2353,2992,1232,73720⟩, 83, 109,
      [⟨coarse42_34_39, coarse42_34_39_ok, 14525⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15700⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 18150⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 22775⟩]⟩,
    ⟨⟨84,35,7600,161,2106,3059,1449,132761⟩, 89, 109,
      [⟨coarse42_34_39, coarse42_34_39_ok, 14075⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14300⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 14700⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 15400⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 16650⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 18925⟩,
      ⟨coarse42_34_39, coarse42_34_39_ok, 22775⟩]⟩,
    ⟨⟨90,35,8400,144,1905,3024,1584,213157⟩, 104, 113,
      [⟨brief46_34_36, brief46_34_36_ok, 14825⟩,
      ⟨brief46_34_36, brief46_34_36_ok, 16325⟩,
      ⟨brief46_34_36, brief46_34_36_ok, 19275⟩,
      ⟨brief46_34_36, brief46_34_36_ok, 22775⟩]⟩,
    ⟨⟨105,35,10400,128,1539,3328,2048,493401⟩, 121, 125,
      [⟨high995, high995_ok, 19400⟩,
      ⟨high995, high995_ok, 22775⟩]⟩,
    ⟨⟨122,35,12400,117,1291,3627,2457,842187⟩, 143, 140,
      [⟨high596, high596_ok, 22775⟩]⟩,
    ⟨⟨144,35,13600,126,1177,4284,3024,897310⟩, 165, 159,
      [⟨high646, high646_ok, 22775⟩]⟩]

private theorem run34x5_ok : Schedule 8800 42 34 5 33 52 run34x5 := by decide +kernel

theorem closed34x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 34 8800 42)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run34x5_ok h.hd

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsCredit
end
