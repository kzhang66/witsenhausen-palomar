/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14NewRapidRowsLowerGrid
public import WitsBenchmark.V14NewRapidRows34Bid4_T
public import WitsBenchmark.V14NewRapidRows34Bid2_T
public import WitsBenchmark.BP_V14NewRapidRows60Pack5_M

@[expose] public section

/- Debit -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows44Support
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc Saving.Hard.Price.Acc.Rows60Binary
set_option maxHeartbeats 35000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {i j l r w g : ℕ} {V W d a x : ℝ}

def Credit (V : ℝ) (j : ℕ) : Prop :=
  ∃ t > 0, 0.36 - 0.07 * step j - 0.0000001 ≤
    ((step j)^2 * shortSum (step (j+1)) t - V) / t

theorem window (hl : l ≤ j) (hr : j ≤ r) (hv : V ≤ W)
    (hw : 0 < w)
    (hg : blockTotal (termRange (5*(l+1)) (5*(r+1)) w 850 12) 185 = g)
    (hx : (0.36-0.07*step l) * payment w + W ≤
       (step l)^2 * (12 * readQ g / 250)) : Credit V j := by
  have hw' : 0 < payment w := by unfold payment; positivity
  have h₁ : ((5*(l+1):ℕ):ℝ)/500 ≤ step (j+1) := by
    unfold step
    push_cast
    linarith only [show (l:ℝ) ≤ j by exact_mod_cast hl]
  have h₂ : step (j+1) ≤ ((5*(r+1):ℕ):ℝ)/500 := by
    unfold step
    push_cast
    linarith only [show (j:ℝ) ≤ r by exact_mod_cast hr]
  have ha : step l ≤ step j := by unfold step; gcongr
  have hh := mul_le_mul (pow_le_pow_left₀ (by unfold step; positivity) ha 2)
    (range_price h₁ h₂ (by decide) hg) (by unfold readQ; positivity) (sq_nonneg _)
  refine ⟨payment w,hw',?_⟩
  rw [le_div_iff₀ hw',le_sub_iff_add_le]
  exact (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [ha]) hw'.le) hv).trans
    (hx.trans hh)

private theorem reward194 (hl : 194 ≤ j) (hr : j ≤ 231) (hv : V ≤ 0.44) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=492518578441030392377644853852726) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward232 (hl : 232 ≤ j) (hr : j ≤ 280) (hv : V ≤ 0.44) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=325978243839217603291397097740617) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward281 (hl : 281 ≤ j) (hr : j ≤ 329) (hv : V ≤ 0.44) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=203800318518092750467847095223145) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward330 (hl : 330 ≤ j) (hr : j ≤ 370) (hv : V ≤ 0.44) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=158668697855841500620306838621849) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward371 (hl : 371 ≤ j) (hr : j ≤ 400) (hv : V ≤ 0.44) :
    Credit V j := by
  exact window (w:=4000000000000000000) (g:=128216277224260721909443904449030) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward401 (hl : 401 ≤ j) (hr : j ≤ 422) (hv : V ≤ 0.44) :
    Credit V j := by
  exact window (w:=4000000000000000000) (g:=98555202619913323518041579013688) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward423 (hl : 423 ≤ j) (hr : j ≤ 438) (hv : V ≤ 0.44) :
    Credit V j := by
  exact window (w:=5000000000000000000) (g:=89248365833321941061255941806642) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward439 (hl : 439 ≤ j) (hr : j ≤ 451) (hv : V ≤ 0.44) :
    Credit V j := by
  exact window (w:=6000000000000000000) (g:=81981209029412372835196950659113) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward452 (hl : 452 ≤ j) (hr : j ≤ 462) (hv : V ≤ 0.44) :
    Credit V j := by
  exact window (w:=8000000000000000000) (g:=80558948286798711295071742873818) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward463 (hl : 463 ≤ j) (hr : j ≤ 472) (hv : V ≤ 0.44) :
    Credit V j := by
  exact window (w:=10000000000000000000) (g:=77718781574858523936700908911489) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward473 (hl : 473 ≤ j) (hr : j ≤ 482) (hv : V ≤ 0.44) :
    Credit V j := by
  exact window (w:=12000000000000000000) (g:=73482318514160101942244024675506) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward483 (hl : 483 ≤ j) (hr : j ≤ 493) (hv : V ≤ 0.44) :
    Credit V j := by
  exact window (w:=15000000000000000000) (g:=69535758866876726195768008315897) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward494 (hl : 494 ≤ j) (hr : j ≤ 510) (hv : V ≤ 0.44) :
    Credit V j := by
  exact window (w:=20000000000000000000) (g:=61966229826066248535162651763087) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem reward511 (hl : 511 ≤ j) (hr : j ≤ 514) (hv : V ≤ 0.44) :
    Credit V j := by
  exact window (w:=60000000000000000000) (g:=90832779851555866437476505460940) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

theorem harmonics (hv : V ≤ 0.44) (hj : 194 ≤ j) : Credit V j := by
  by_cases hj231 : j ≤ 231
  · exact reward194 (by omega) hj231 hv
  by_cases hj280 : j ≤ 280
  · exact reward232 (by omega) hj280 hv
  by_cases hj329 : j ≤ 329
  · exact reward281 (by omega) hj329 hv
  by_cases hj370 : j ≤ 370
  · exact reward330 (by omega) hj370 hv
  by_cases hj400 : j ≤ 400
  · exact reward371 (by omega) hj400 hv
  by_cases hj422 : j ≤ 422
  · exact reward401 (by omega) hj422 hv
  by_cases hj438 : j ≤ 438
  · exact reward423 (by omega) hj438 hv
  by_cases hj451 : j ≤ 451
  · exact reward439 (by omega) hj451 hv
  by_cases hj462 : j ≤ 462
  · exact reward452 (by omega) hj462 hv
  by_cases hj472 : j ≤ 472
  · exact reward463 (by omega) hj472 hv
  by_cases hj482 : j ≤ 482
  · exact reward473 (by omega) hj482 hv
  by_cases hj493 : j ≤ 493
  · exact reward483 (by omega) hj493 hv
  by_cases hj510 : j ≤ 510
  · exact reward494 (by omega) hj510 hv
  by_cases hj514 : j ≤ 514
  · exact reward511 (by omega) hj514 hv
  have hs : 5.15 ≤ step j := by
    have h : (515:ℝ) ≤ j := by exact_mod_cast (show 515 ≤ j by omega)
    unfold step
    linarith only [h]
  refine ⟨1000000000,by norm_num,?_⟩
  have hp := (short_lower (show (0:ℝ)<1000000000 by norm_num) (step (j+1))).1
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000000000)]
  linarith only [mul_nonneg (sq_nonneg (step j)) hp,hs,hv]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows44Support

end
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsDebit
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc
set_option maxHeartbeats 45000000
set_option maxRecDepth 52000
set_option Elab.async false

/-- L is the first displacement cell, K is the excluded risk endpoint.
    The quadratic coefficients are in hundred-thousandths. -/
structure Policy where
  L : ℕ
  K : ℕ
  P : ℕ
  U : ℕ
  Q : ℕ
  A : ℕ
  Z : ℕ
  e : ℕ
  Y : ℕ


def cosHi (j : ℕ) : ℕ :=
  let n := j/64
  let bits : ℕ := if n < 2 then (if n < 1 then 0x6f4210b0b00501b07336a23b70068ff85f45f9c4197a9bbc070f5062ddbd6b6bb4817f669698648b05cde5b4c94a20167b045d1f7bc05702fa99392b81508d226237cf0514d2caf50fe413a035dd8621004bbe78ddfba341241900b573ef046585bfcc0b5010ed3e8ceb8a10411c48059d6340fa39c7bbc2de03c0ba3b1fa8ac0e65021503e6e03727ca1aa5e9c0d31c4a2201e9032720a5ae81ec0c0a3661bc5de02deba736d058c0aeea671ce31f02995d6c4cdb4809df60ba6768d02571c21aad6d008dcadd9645070218084fe1416407e6d30efb69501dc32d98872b006fe122b33c0401a3abc2f1b42c0622a97c46e5e016e822ddda4f80554d3bdf33b1013cc4556f43c40494c809c3099010e7f8a5cb46003e2b9c84c9d900e3c02f5ec648033ed8a36f53d00bc91b5e0300c02a95079914ab0098fe9aed631002224951e120d0079106465c97001a9e7519ee61005ccf9e6f2e7801404ab26f1d0004443d92c006c00e58fb9ba63f002f73a6b508300099ceb11c152001e6499572208005d1bdfe1e3b00111b42156f64002f87859e34400079b2f70685c00111dd5cea3c0001e6ec7220780001e6f497e7e else 0x15026ad7a4e2ac533a26a401a22149a3777e7ad645195df132163414304e17644b844feaf7fa548ca13c4cb100f447c4e39e3a091c051357cb2985e5e04c8315f4186d212e96b915a08844ac7046b6843b1279c9d3428acc490625e5cfab5120903d13297604740f28b99a0b119737bb59d6404577e3ade3845112484080fac8c43ab73a62373c10b1076babb48c41dc1db567dfe103ce0d04d9d04400a5de3592420fc82f4d96a2d83e36b0dd05f3f0f53122056dc603c6193d38381b0edda8a230907c3a8b845a6a4e60e68124133d6bc38b50046389980df26e7774bf7836de858aa372f0d7cdcc29e449035089218df7070d077c9b8444243333a3bdea0fb0c926d6db6c70c31603800dcc930c1dce8f18d44c2f8ecc0152d970ba9bf377d11f42dbfdc55eabdd0b365e784a72442bf3e4eaec5d20ac3cb342b29a02a2b60e11cc960a522416c8277c2866ca6cc87b509e1878c9348a026a69ab50cdb8097213baa2755824eb49b369da00903e6769dda0023354e13a442d08971d3ec3627c21851d1401690082bd532019c281fdb2a65e4a8a07c22b082c1b4c1e37e80ed7260075a3b0a4b7a241c9bc64a02158)
    else (if n < 3 then 0x1c697303de9ee4719b2926379e51c632e6d7a1f2c717a7eb5dfdbd1c591e579d9eb8714aab28f62bd1c4b4573e024b4710bbb4cf18fa1c39a7772f544470bdbffaca1651c244918d167f87060ce12765361c0b301122053c6ff4fe7554d9f1bee63180a3e346f7a6dff8339b1bcde9e3342b0c6ef13d80244741ba9cd23fa95d86e5991b097c0b1b8216851546986db3932aa5a871b56d0a8028ec06cff6e5d9ff7f1b2807222ec59c6c3d53827d9301af5c679da78906b6d768ef1ab31ac01c22c023c06a900f27830791a87167a7a58e069a55890a6e9c1a4ac4c4ab4ad068ad919ee38dd1a0b3726e6c5c467a8fca5fe83319c87ea45fabbc6697df673b6031982ad195a1dbc657a82feaf9021939d5366389ac645133cfb03bb18ee0a7b51e490631c41705f897189f61320b680861dbfe945eaec184dee691838986090c0f6aa85d17f9c7edff692c5f3ae142a895817a3044770ddd45ddabafc6aafe1749baaf3d9df45c70ac682f81f16ee030c2032e85afd167126a36168ff5eb56bd4059805c8f7ee77162fac7a10772c57fae4adc5e1015cd407eb0662c566d170d9fbad1568cc51e70a2c54d75e2bdeb07 else 0x1c6bea6d434b3871aca1bb74d70)
  (bits >>> (54*(j%64))) % 18014398509481984

private theorem capCos : ∀ j : Fin 194,
    10^19 + 40 ≤ (cosHi j:ℤ)*10000 + wave (j.val+1) 0 19 := by decide +kernel

theorem cos_bound {j : ℕ} (hj : j < 194) :
    1 - Real.cos (freq*step (j+1)) ≤ (cosHi j:ℝ)/10^15 := by
  have ht : 10^19+40 ≤ (cosHi j:ℝ)*10000 + wave (j+1) 0 19 := by
    exact_mod_cast (capCos ⟨j,hj⟩)
  have h : ((j+1:ℕ):ℝ) ≤ 194 := by exact_mod_cast (show j+1 ≤ 194 by omega)
  have hx : step (j+1) ≤ 1.94 := by unfold step;linarith only [h]
  have h₂ : freq ≤ 2 := by nlinarith only [freq_sq,freq_pos]
  have h₃ : 0 ≤ step (j+1) := by unfold step;positivity
  have h₄ : |freq*step (j+1)| ≤ 4 := by
    rw [abs_of_nonneg (mul_nonneg freq_pos.le h₃)]
    linarith only [mul_le_mul h₂ hx h₃ (by norm_num)]
  have he := sine_poly h₄
  have hc := (abs_le.mp (wave_err (j+1) 0 19)).2
  norm_num only [Nat.cast_ofNat] at hc
  linarith only [ht,hc,(abs_lt.mp he.2).1]

theorem negative_cos {j k K : ℕ} (hj : j < 194) (hk : k < K) :
    -((K-35:ℕ):ℝ)/100 * ((cosHi j:ℝ)/10^15) ≤
      (0.35-((k:ℝ)+1)/100) * (1-Real.cos (freq*
        (if ((k:ℝ)+1)/100 ≤ 0.35 then step j else step (j+1)))) := by
  split
  · rename_i h
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)) (by positivity))
      (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.cos_le_one _)))
  have hx : (k:ℝ)+1 ≤ 35+((K-35 : ℕ):ℝ) := by exact_mod_cast (show k+1 ≤ 35+(K-35) by omega)
  exact (mul_le_mul_of_nonpos_left (cos_bound hj)
    (show -((K-35 : ℕ):ℝ)/100 ≤ 0 from
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hx]) (sub_nonneg.mpr (Real.cos_le_one _)))


def Angles (b : Policy) : Prop :=
  ∀ j : Fin 194, b.P*j.val*j.val ≤ 10*b.e ∨
    (b.P*j.val*j.val-10*b.e)*10^9 + 10*(b.K-35)*cosHi j.val ≤
      2*b.L*sinLo j.val+4000000000000*j.val*j.val
instance (b : Policy) : Decidable (Angles b) := by unfold Angles;infer_instance

def Valid (b : Policy) : Prop :=
  b.K ≤ 44 ∧ 4000 ≤ b.P ∧ b.Q ≤ 4000 ∧ b.U ≤ 193 ∧ b.A ≤ 5000 ∧
  16000000 ≤ b.P*b.Q ∧ b.P*b.U = 400*(b.A) ∧ b.Z+10*b.U = b.A ∧
  b.Z ≤ 25*b.L ∧ 1000000*b.K+64000*b.Z ≤ 64000*25*b.L+40*b.Z*b.U ∧
  7000+8*b.Z ≤ 200*b.L ∧
  1000000*b.K+10+1940*(7000+8*b.Z) ≤ 36000000+b.e+40*b.Z*b.U+1940*200*b.L ∧
  1000*b.e ≤ b.Q*b.Y*b.Y ∧ b.Y ≤ 3000 ∧ (b.Y ≤ b.A ∨ b.Q=4000) ∧ Angles b
instance (b : Policy) : Decidable (Valid b) := by unfold Valid;infer_instance

def P (b : Policy) : ℝ := (b.P:ℝ)/100000
def Q (b : Policy) : ℝ := (b.Q:ℝ)/100000
def y (b : Policy) : ℝ := ((b.A:ℝ))/1000
def z (b : Policy) : ℝ := (b.Z:ℝ)/1000
def w (b : Policy) : ℝ := step b.U
def a (b : Policy) : ℝ := (b.A:ℝ)/1000

def offset (b : Policy) := (b.Y:ℝ)/1000
def bill (b : Policy) := (b.e:ℝ)/10^8

structure Facts (b : Policy) : Prop where
  hk : b.K ≤ 44
  hp : 0.04 ≤ P b
  hq : Q b ≤ 0.04
  hw : w b ≤ 1.93
  ha : a b ≤ 5
  hY : y b = a b
  hpq : 0.0016 ≤ P b * Q b
  hpw : P b * w b = 0.04*y b
  hqy : 0.04*w b ≤ Q b * y b
  hzw : z b+w b = y b
  hfar : z b ≤ (b.L:ℝ)/40
  hcost : (b.K:ℝ)/100 ≤ 0.64*((b.L:ℝ)/40-z b)+0.04*z b*w b
  slope : 0.07+0.08*z b ≤ 0.002*b.L
  match_at : (b.K:ℝ)/100+0.0000001+1.94*(0.07+0.08*z b) ≤
    0.36+bill b+0.04*z b*w b+1.94*(0.002*b.L)
  paid : bill b ≤ Q b*(offset b)^2
  hcap : offset b ≤ 3
  safe : offset b ≤ a b ∨ Q b=0.04
  angles : Angles b

variable {b : Policy} {d k j : ℕ} {x t V : ℝ}

theorem facts (hb : Valid b) : Facts b := by
  obtain ⟨hk,hp,hq,hw,ha,hpq,hpw,hzw,hfar,hcost,hslope,hmatch,hpay,hcap,hsafe,hangle⟩ := hb
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr hp
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr hq
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr hw
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr ha
  have h₅ := Nat.cast_le (α:=ℝ) |>.mpr hpq
  have h₆ := congrArg (fun n : ℕ => (n:ℝ)) hpw
  have h₇ := congrArg (fun n : ℕ => (n:ℝ)) hzw
  have h₈ := Nat.cast_le (α:=ℝ) |>.mpr hfar
  have h₉ := Nat.cast_le (α:=ℝ) |>.mpr hcost
  have h₁₀ := Nat.cast_le (α:=ℝ) |>.mpr hslope
  have h₁₁ := Nat.cast_le (α:=ℝ) |>.mpr hmatch
  push_cast at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  have hc : 0.0016 ≤ P b*Q b := by unfold P Q;linarith only [h₅]
  have he : P b*w b=0.04*y b := by unfold P w y step;linarith only [h₆]
  have hf : 0.04*w b ≤ Q b*y b := by
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ w b by unfold w step; positivity),congrArg (fun x : ℝ => x*Q b) he]
  refine ⟨hk,?_,?_,?_,?_,?_,hc,he,hf,?_,?_,?_,?_,?_,?_,?_,?_,hangle⟩
  · unfold P;linarith only [h₁]
  · unfold Q;linarith only [h₂]
  · unfold w step;linarith only [h₃]
  · unfold a;linarith only [h₄]
  · rfl
  · unfold z w y step;linarith only [h₇]
  · unfold z;linarith only [h₈]
  · unfold z w step;linarith only [h₉]
  · unfold z;linarith only [h₁₀]
  · unfold z w step bill;linarith only [h₁₁]
  · have h := Nat.cast_le (α:=ℝ) |>.mpr hpay
    push_cast at h
    unfold bill Q offset
    linarith only [h]
  · unfold offset
    linarith only [show (b.Y:ℝ) ≤ 3000 by exact_mod_cast hcap]
  · rcases hsafe with h|h
    · exact Or.inl (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))
    exact Or.inr (by norm_num [Q,h])

private theorem bill_nonneg (b : Policy) : 0 ≤ bill b := by unfold bill; positivity

def ledger (b : Policy) (j : ℕ) : ℤ :=
  (b.P:ℤ)*j*j - (if b.U < j then ((b.P:ℤ)-4000)*((j:ℤ)-b.U)^2 else 0) - 10*(b.e:ℤ)

private theorem small (hj : j ≤ b.U) :
    (ledger b j:ℝ)/10^9 = P b*(step j)^2-bill b := by
  rw [ledger,if_neg (by omega),P,step,bill]
  push_cast
  ring

private theorem large (hb : Facts b) (hj : b.U < j) :
    (ledger b j:ℝ)/10^9 = 0.04*(step j)^2+0.08*z b*step j-0.04*z b*w b-bill b := by
  have h : P b*w b-0.04*w b = 0.04*z b := by linarith only [hb.hpw,hb.hzw]
  have he := congrArg (fun x : ℝ => x*step j) h
  have hf := congrArg (fun x : ℝ => x*w b) h
  rw [ledger,if_pos hj,bill]
  unfold P w step at he hf
  unfold w step
  push_cast
  linarith only [he,hf]

theorem before (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (hj : j < 194) :
    (ledger b j:ℝ)/10^9 ≤ max 0 (firstGrid (((k:ℝ)+1)/100) ((d:ℝ)/40) (step j) (step (j+1))) := by
  have hp : 4000 ≤ (b.P:ℝ) := by have h := hb.hp;unfold P at h;linarith only [h]
  have he : (ledger b j:ℝ) ≤ ((b.P*j*j-10*b.e:ℕ):ℝ) := by
    have h : (b.P:ℝ)*j*j-10*b.e ≤ ((b.P*j*j-10*b.e:ℕ):ℝ) := by
      have hx : b.P*j*j ≤ b.P*j*j-10*b.e+10*b.e := by omega
      have ht := Nat.cast_le (α:=ℝ) |>.mpr hx
      push_cast at ht
      linarith only [ht]
    refine le_trans ?_ h
    unfold ledger
    split
    · push_cast
      linarith only [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg ((j:ℝ)-b.U))]
    push_cast
    linarith
  refine (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 10^9)).trans ?_
  rcases hb.angles ⟨j,hj⟩ with hu|hu
  · have h : b.P*j*j ≤ 10*b.e := hu
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div]
    exact le_max_left _ _
  apply le_max_of_le_right
  have hx := hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (sinLo j)
     (Nat.mul_le_mul_left 2 hd)) _)
  have hy := Nat.cast_le (α:=ℝ) |>.mpr hx
  push_cast at hy
  obtain ⟨_,hs⟩ := local_wave hj (true_angles ⟨j,hj⟩)
  have hs' := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) d)
  have hc := negative_cos hj hk
  unfold firstGrid
  unfold step at *
  linarith only [hy,hc,hs']

theorem pay_ledger (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (D : ℝ) :
    ∀ j < 800, ∃ t > 0, (ledger b j:ℝ)/10^9 ≤
      entryFloor false (((k:ℝ)+1)/100) ((d:ℝ)/40) D t j := by
  intro j _
  by_cases hj : j < 194
  · refine ⟨1,one_pos,?_⟩
    simp only [entryFloor,Bool.false_eq_true,if_false,savedLower,if_pos hj]
    exact le_max_of_le_right (before hb hd hk hj)
  have hK := hb.hk
  have hU : b.U ≤ 193 := by
    have h := hb.hw
    unfold w step at h
    exact_mod_cast (show (b.U:ℝ) ≤ 193 by linarith only [h])
  have hV : ((k:ℝ)+1)/100 ≤ 0.44 := by
    have he : (k:ℝ) ≤ 43 := by exact_mod_cast (show k≤43 by omega)
    linarith only [he]
  obtain ⟨t,ht,he⟩ := Rows44Support.harmonics (j:=j) hV (by omega)
  refine ⟨t,ht,?_⟩
  simp only [entryFloor,Bool.false_eq_true,if_false]
  apply le_max_of_le_left
  rw [large hb (by omega),harmonicCell]
  have h₀ : 1.94 ≤ step j := by
    have hj' : (194:ℝ) ≤ j := by exact_mod_cast (show 194 ≤ j by omega)
    unfold step
    linarith only [hj']
  have h₁ : (b.L:ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (k:ℝ)+1 ≤ b.K := by exact_mod_cast (show k+1 ≤ b.K by omega)
  linarith only [bill_nonneg b,he,h₂,hb.match_at,mul_le_mul_of_nonneg_right hb.slope (sub_nonneg.mpr h₀),
    mul_le_mul_of_nonneg_right h₁ (by unfold step; positivity : 0 ≤ step j)]

def top (b : Policy) (x : ℝ) :=
  0.0008*x + Q b*x^2 + (0.04-Q b)*rightPiece (y b) x + bill b

private theorem young (hb : Facts b) (x t : ℝ) :
    0.08*x*t-P b*t^2 ≤ Q b*x^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < P b by linarith only [hb.hp])
  linarith only [sq_nonneg (P b*t-0.04*x),mul_le_mul_of_nonneg_right hb.hpq (sq_nonneg x)]

private theorem late_top (hb : Facts b) (hx : y b ≤ x) :
    0.0008*x+0.04*(x-z b)^2+0.04*z b*w b + bill b ≤ top b x := by
  rw [top,rightPiece,max_eq_left (sub_nonneg.mpr hx)]
  rw [show z b=y b-w b by linarith only [hb.hzw]]
  have he : 0 ≤ 2*x-y b := by
    linarith only [hx,show 0 ≤ y b by unfold y;positivity]
  linarith only [mul_le_mul_of_nonneg_right hb.hqy he]

theorem score_at (hb : Facts b) (x : ℝ) (j : ℕ) :
    0.08*x*step (j+1)-(ledger b j:ℝ)/10^9 ≤ top b x := by
  have hs : step (j+1) = step j+0.01 := by unfold step;push_cast;ring
  rw [hs]
  have hz := mul_nonneg (sub_nonneg.mpr hb.hq)
    (show 0 ≤ rightPiece (y b) x from sq_nonneg _)
  rcases le_or_gt j b.U with hj|hj
  · rw [small hj,top]
    linarith only [young hb x (step j),hz]
  rw [large hb hj]
  rcases le_total x (y b) with hx|hx
  · have hh : w b ≤ step j := by
      unfold w step
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hj.le) (by norm_num)
    have ht := congrArg (fun z : ℝ => z*w b) hb.hpw
    rw [top]
    linarith only [young hb x (w b),hz,ht,
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hh),
      sq_nonneg (step j-w b),congrArg (fun z : ℝ => z*step j) hb.hzw,
      congrArg (fun z : ℝ => z*w b) hb.hzw]
  linarith only [late_top hb hx,sq_nonneg (step j + z b - x)]

private theorem far_identity (V d x : ℝ) :
    Saving.far V d x = V + 0.64*(x-d-4) + 0.04*rightPiece (d+8) x := by
  unfold Saving.far rightPiece
  rcases le_total (d+8) x with h|h
  · rw [max_eq_right (by linarith : d+8-x ≤ 0),max_eq_left (by linarith : 0 ≤ x-(d+8))]
    ring
  rw [max_eq_left (by linarith : 0 ≤ d+8-x),max_eq_right (by linarith : x-(d+8) ≤ 0)]
  ring

theorem positive_top (hb : Facts b) (hx : 0 ≤ x) : 0 ≤ top b x := by
  have haux := sub_nonneg.mpr hb.hq
  have : 0 ≤ Q b := by unfold Q;positivity
  unfold top rightPiece bill
  positivity

theorem far_upper (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (hx : 0 ≤ x) :
    Saving.far (((k:ℝ)+1)/100) ((d:ℝ)/40) x ≤ top b x := by
  have hd' : (b.L:ℝ) ≤ d := by exact_mod_cast hd
  have hv : (k:ℝ)+1 ≤ b.K := by exact_mod_cast (show k+1 ≤ b.K by omega)
  have hh : rightPiece ((d:ℝ)/40+8) x ≤ rightPiece (z b+8) x := by
    unfold rightPiece
    apply pow_le_pow_left₀ (le_max_right _ _)
    exact max_le_max (by linarith only [hd',hb.hfar]) le_rfl
  refine le_trans (b:=Saving.far (0.04*z b*w b) (z b) x) ?_ ?_
  · rw [far_identity,far_identity]
    linarith only [hv,hd',hh,hb.hcost]
  rcases le_total x (y b) with h|h
  · rw [far_identity,rightPiece,max_eq_right (by linarith only [h,hb.hw,hb.hzw] : x-(z b+8) ≤ 0)]
    have hz : z b ≤ 5.05 := by
      linarith only [hb.hzw,hb.hY,hb.ha,show 0 ≤ w b by unfold w step; positivity]
    have hzw := mul_le_mul hz hb.hw (by unfold w step; positivity) (by norm_num)
    refine le_trans ?_ (positive_top hb hx)
    linarith only [hzw,h,hb.hw,hb.hzw]
  rw [Saving.far]
  linarith only [bill_nonneg b,hx,late_top hb h,sq_nonneg (max (z b+8-x) 0)]


def entry (b : Policy) (j : ℕ) := max 0 (ledger b j)
def slope (b : Policy) := 0.0008+2*Q b*offset b
def tight (b : Policy) (x : ℝ) :=
  slope b*x + Q b*rightPiece (offset b) x + (0.04-Q b)*rightPiece (a b) x

theorem usable (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (D : ℝ) :
    ∀ j < 800, ∃ t > 0, (entry b j:ℝ)/10^9 ≤
      entryFloor false (((k:ℝ)+1)/100) ((d:ℝ)/40) D t j := by
  intro j hj
  obtain ⟨t,ht,he⟩ := pay_ledger hb hd hk D j hj
  refine ⟨t,ht,?_⟩
  rw [entry,Int.cast_max,Int.cast_zero,← max_div_div_right (by positivity),zero_div]
  refine max_le ?_ he
  simp only [entryFloor,Bool.false_eq_true,if_false,savedLower]
  refine le_max_of_le_right ?_
  split
  · exact le_max_left _ _
  exact le_rfl

private theorem slope_pos (b : Policy) : 0 ≤ slope b := by
  unfold slope Q offset
  positivity

private theorem positive_tight (hb : Facts b) (hx : 0 ≤ x) :
    0 ≤ tight b x := by
  have hh := sub_nonneg.mpr hb.hq
  have hs := slope_pos b
  have : 0 ≤ Q b := by unfold Q;positivity
  unfold tight rightPiece
  positivity

theorem high (hb : Facts b) (hx : offset b ≤ x) : top b x ≤ tight b x := by
  rw [top,tight,hb.hY,slope,show rightPiece (offset b) x=(x-offset b)^2 by rw [rightPiece,max_eq_left (sub_nonneg.mpr hx)]]
  linarith only [hb.paid]

theorem point_score (hb : Facts b) (i j : ℕ) :
    (Saving.score (entry b) i j:ℝ)/10^9 ≤ tight b (Saving.knot i) := by
  have hx : 0 ≤ Saving.knot i := by unfold Saving.knot; positivity
  have hh : (ledger b j:ℝ)/10^9 ≤ (entry b j:ℝ)/10^9 :=
    div_le_div_of_nonneg_right (by exact_mod_cast (le_max_right (0:ℤ) (ledger b j))) (by norm_num)
  have hz : 0 ≤ (entry b j:ℝ)/10^9 :=
    div_nonneg (by exact_mod_cast (le_max_left (0:ℤ) (ledger b j))) (by norm_num)
  rw [scale_score]
  rcases le_or_gt (offset b) (Saving.knot i) with he|he
  · exact (sub_le_sub_left hh _).trans ((score_at hb _ j).trans (high hb he))
  have h₀ : (0.04-Q b)*rightPiece (a b) (offset b)=0 := by
    rcases hb.safe with h|h
    · rw [rightPiece,max_eq_right (sub_nonpos.mpr h)]
      ring
    rw [h]
    ring
  have hh' := (score_at hb (offset b) j).trans (high hb le_rfl)
  rw [tight,h₀,rightPiece,sub_self,max_self] at hh'
  have h₁ : 0.08*offset b*step (j+1) - (entry b j:ℝ)/10^9 ≤ slope b*offset b := by
    linarith only [hh',hh]
  have h₂ : 0.08*Saving.knot i*step (j+1) - (entry b j:ℝ)/10^9 ≤ slope b*Saving.knot i := by
    apply le_of_mul_le_mul_left _ (show 0 < offset b by linarith only [he,hx])
    linarith only [mul_le_mul_of_nonneg_left h₁ hx,
      mul_nonneg (sub_nonneg.mpr he.le) hz]
  unfold tight
  exact h₂.trans ((le_add_of_nonneg_right
    (mul_nonneg (show 0 ≤ Q b by unfold Q; positivity) (sq_nonneg _))).trans
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hb.hq) (sq_nonneg _))))

theorem far_tight (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (hx : 0 ≤ x) :
    Saving.far (((k:ℝ)+1)/100) ((d:ℝ)/40) x ≤ tight b x := by
  rcases le_or_gt (offset b) x with h|h
  · exact (far_upper hb hd hk hx).trans (high hb h)
  have hd' : (0:ℝ) ≤ d := by positivity
  have hv : (k:ℝ) ≤ 43 := by
    have := hb.hk
    exact_mod_cast (show k ≤ 43 by omega)
  rw [far_identity,rightPiece,max_eq_right (by linarith only [h,hd',hb.hcap] : x-((d:ℝ)/40+8) ≤ 0)]
  linarith only [h,hv,hd',hb.hcap,positive_tight hb hx]

theorem knot_upper (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (i : ℕ) :
    savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (entry b) i ≤ tight b (Saving.knot i) := by
  have hx : 0 ≤ Saving.knot i := by unfold Saving.knot; positivity
  have he : (winningScore (entry b) i:ℝ)/10^9 ≤ tight b (Saving.knot i) := by
    rw [winningScore,Int.cast_max,Int.cast_zero,←max_div_div_right (by positivity),zero_div]
    exact max_le (positive_tight hb hx) (point_score hb i _)
  simp only [savedCeil,Bool.false_eq_true,false_and,if_false]
  exact max_le he (far_tight hb hd hk hx)

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsDebit
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsDebit
open Parameters Local Local.Low TableBound Trace Packet Central Saving
set_option maxHeartbeats 38000000
set_option maxRecDepth 50000
set_option Elab.async false
variable {b : Policy} {p : Parameters} {n m d k : ℕ} {x lo hi u v V : ℝ}

def envelope (b : Policy) (x : ℝ) :=
  slope b*x+Q b*rightPiece (offset b) x+0.000025+
    (0.04-Q b)*rightPiece (a b) x+0.10*rightPiece 8 x

theorem whole (b : Policy) (p : Parameters) (r : ℝ) :
    Integrable (fun x => envelope b (x-r)) p.source :=
  ((((((Rows60Second.id_int p).sub (integrable_const r)).const_mul _).add
    ((right_integrable p r (offset b)).const_mul _)).add (integrable_const _)).add
    ((right_integrable p r (a b)).const_mul _)).add
    ((right_integrable p r 8).const_mul _)

private theorem taylor (s t x : ℝ) :
    rightPiece s t ≤ rightPiece s x + 2*max (x-s) 0*(t-x)+(t-x)^2 := by
  unfold rightPiece
  rcases le_total x s with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    rcases le_total t s with h'|h'
    · rw [max_eq_right (sub_nonpos.mpr h')]
      linarith only [sq_nonneg (t-x)]
    rw [max_eq_left (sub_nonneg.mpr h')]
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h') (show t-s ≤ t-x by linarith only [h]) 2]
  rw [max_eq_left (sub_nonneg.mpr h)]
  rcases le_total t s with h'|h'
  · rw [max_eq_right (sub_nonpos.mpr h')]
    linarith only [sq_nonneg (t-s)]
  rw [max_eq_left (sub_nonneg.mpr h')]
  exact le_of_eq (by ring)

theorem point (hb : Facts b) (he : lo ≤ x) (hf : x ≤ hi)
    (hs : hi ≤ lo+0.05) (hl : lo < hi) (_hx : 0 ≤ x)
    (hu : u ≤ tight b lo) (hv : v ≤ tight b hi) :
    Saving.chord lo hi u v x ≤ envelope b x := by
  let m := slope b + Q b*(2*max (x-offset b) 0-2*x) + (0.04-Q b)*(2*max (x-a b) 0-2*x)
  let c := Q b*(rightPiece (offset b) x - 2*max (x-offset b) 0*x + x^2) +
    (0.04-Q b)*(rightPiece (a b) x - 2*max (x-a b) 0*x + x^2)
  have ht (t : ℝ) : tight b t ≤ m*t+0.04*t^2+c := by
    unfold m c tight
    linarith only [mul_le_mul_of_nonneg_left (taylor (a b) t x) (sub_nonneg.mpr hb.hq),
      mul_le_mul_of_nonneg_left (taylor (offset b) t x) (show 0 ≤ Q b by unfold Q;positivity)]
  have h₃ : Saving.chord lo hi u v x ≤
      Saving.chord lo hi (m*lo+0.04*lo^2+c) (m*hi+0.04*hi^2+c) x :=
    add_le_add
     (mul_le_mul_of_nonneg_left (hu.trans (ht lo)) (div_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hl.le)))
     (mul_le_mul_of_nonneg_left (hv.trans (ht hi)) (div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hl.le)))
  rw [Early.Rows60Extras.chord_quad hl] at h₃
  have h₄ : (x-lo)*(hi-x) ≤ 0.000625 := by
    linarith only [sq_nonneg (x-lo-0.025),mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hs)]
  unfold envelope
  unfold m c at h₃
  linarith only [h₃,h₄,show 0 ≤ rightPiece 8 x from sq_nonneg _]

theorem sum_upper (hp : p.σ=5) (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K)
    (r : ℝ) (n : ℕ) :
    Saving.hats p r (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (entry b)) n +
      (∫ x in Ioi (r+Saving.knot n), envelope b (x-r) ∂p.source) ≤
      ∫ x in Ioi r, envelope b (x-r) ∂p.source := by
  induction n with
  | zero => simp [Saving.hats,Saving.knot]
  | succ n ih =>
    have hl := Rows60Second.rise n
    obtain ⟨hc,he⟩ := Saving.hat_integral hp r
      (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (entry b) n)
      (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (entry b) (n+1)) hl.le
    have hh := whole b p r
    rw [Saving.split_tail hh (show r+Saving.knot n ≤ r+Saving.knot (n+1) by linarith only [hl])] at ih
    rw [Saving.hats,Finset.sum_range_succ,add_assoc,←he]
    refine le_trans (add_le_add le_rfl (add_le_add ?_ le_rfl)) ih
    apply setIntegral_mono_on hc.integrableOn hh.integrableOn measurableSet_Ioc
    intro x hx
    have hz : 0 ≤ Saving.knot n := by unfold Saving.knot;positivity
    exact point hb (by linarith only [hx.1]) (by linarith only [hx.2])
      (Rows60Second.span n) hl (by linarith only [hx.1,hz])
      (knot_upper hb hd hk _) (knot_upper hb hd hk _)

theorem tail_point (hb : Facts b) (hv : V ≤ 0.44) (hx : 16 ≤ x) :
    V+0.04*x^2 ≤ envelope b x := by
  have h₀ : 0 ≤ x-5 := by linarith only [hx]
  have h₁ := pow_le_pow_left₀ h₀ (show x-5 ≤ x-a b by linarith only [hb.ha]) 2
  have h₂ := pow_le_pow_left₀ h₀ (show x-5 ≤ x by linarith) 2
  have ht := high hb (show offset b ≤ x by linarith only [hx,hb.hcap])
  rw [top,hb.hY] at ht
  unfold tight at ht
  unfold envelope
  rw [show rightPiece 8 x=(x-8)^2 by rw [rightPiece,max_eq_left (by linarith only [hx])]]
  rw [
    show rightPiece (a b) x=(x-a b)^2 by rw [rightPiece,max_eq_left (by linarith only [hx,hb.ha])]] at ht ⊢
  linarith only [ht,bill_nonneg b,hv,hx,sq_nonneg (x-16),
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb.hq),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ Q b by unfold Q; positivity)]

theorem mean (b : Policy) (hp : p.σ=5) (r : ℝ) :
    (∫ x in Ioi r, envelope b (x-r) ∂p.source)/tail p r =
      slope b*(Calc.rate p r-r)+Q b*rightEffort p r (offset b)+0.000025+
        (0.04-Q b)*rightEffort p r (a b)+0.10*rightEffort p r 8 := by
  have he := trial_right hp r (show 0 ≤ offset b by unfold offset;positivity)
  have ht := trial_right hp r (show 0 ≤ a b by unfold a; positivity)
  have hf := trial_right hp r (by norm_num : (0:ℝ) ≤ 8)
  rw [conditional_formula] at ht he hf
  change (∫ x in Ioi r, rightPiece (offset b) (x-r) ∂p.source)/tail p r = rightEffort p r (offset b) at he
  change (∫ x in Ioi r, rightPiece (a b) (x-r) ∂p.source)/tail p r = rightEffort p r (a b) at ht
  change (∫ x in Ioi r, rightPiece 8 (x-r) ∂p.source)/tail p r = rightEffort p r 8 at hf
  have ha : Integrable (fun x => slope b*(x-r)) p.source :=
    ((Rows60Second.id_int p).sub (integrable_const r)).const_mul _
  have hq := (right_integrable p r (offset b)).const_mul (Q b)
  have hc := integrable_const (μ:=p.source) (0.000025:ℝ)
  have hd := (right_integrable p r (a b)).const_mul (0.04-Q b)
  have h8 := (right_integrable p r 8).const_mul (0.10:ℝ)
  have hab : Integrable (fun x => slope b*(x-r)+Q b*rightPiece (offset b) (x-r)) p.source := ha.add hq
  have habc : Integrable (fun x => slope b*(x-r)+Q b*rightPiece (offset b) (x-r)+0.000025) p.source :=
    hab.add hc
  have habcd : Integrable (fun x => slope b*(x-r)+Q b*rightPiece (offset b) (x-r)+0.000025+
      (0.04-Q b)*rightPiece (a b) (x-r)) p.source := habc.add hd
  unfold envelope
  rw [integral_add habcd.integrableOn h8.integrableOn,
    integral_add habc.integrableOn hd.integrableOn, integral_add hab.integrableOn hc.integrableOn,
    integral_add ha.integrableOn hq.integrableOn,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul,add_div,add_div,add_div,add_div,
    mul_div_assoc (slope b),mul_div_assoc (Q b),mul_div_assoc (0.04-Q b),mul_div_assoc (0.10:ℝ),
    he,ht,hf,Rows60Second.moment hp,Rows60Second.late,div_self (tpos p r).ne',mul_one]
  change slope b*(Calc.rate p r-r)+Q b*rightEffort p r (offset b)+tail p r*(0.000025)/tail p r+
    (0.04-Q b)*rightEffort p r (a b)+0.10*rightEffort p r 8 = _
  rw [mul_div_cancel_left₀ _ (tpos p r).ne']

theorem average (hp : p.σ=5) (hb : Facts b) (hd : b.L ≤ d) (hk : k < b.K) (r : ℝ) :
    Saving.Aupper p r (((k:ℝ)+1)/100)
      (savedCeil false (((k:ℝ)+1)/100) ((d:ℝ)/40) (entry b)) ≤
      slope b*(Calc.rate p r-r)+Q b*rightEffort p r (offset b)+0.000025+
        (0.04-Q b)*rightEffort p r (a b)+0.10*rightEffort p r 8 := by
  have hh := sum_upper hp hb hd hk r 320
  rw [show Saving.knot 320 = 16 by norm_num [Saving.knot]] at hh
  have hv : ((k:ℝ)+1)/100 ≤ 0.44 := by
    have hK := hb.hk
    have ht : (k:ℝ) ≤ 43 := by exact_mod_cast (show k ≤ 43 by omega)
    linarith only [ht]
  obtain ⟨hi,he⟩ := after_integral hp r (((k:ℝ)+1)/100)
  have hz : after p r (((k:ℝ)+1)/100) ≤ ∫ x in Ioi (r+16), envelope b (x-r) ∂p.source := by
    rw [←he]
    apply setIntegral_mono_on hi.integrableOn (whole b p r).integrableOn measurableSet_Ioi
    intro x hx
    exact tail_point hb hv (by linarith only [mem_Ioi.mp hx])
  unfold Saving.Aupper
  exact (div_le_div_of_nonneg_right ((add_le_add le_rfl hz).trans hh) (tpos p r).le).trans
    (mean b hp r).le

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsDebit
end

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsDebit
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price Calc.Rows60RayCap
open Calc (pt)
open Rows60Rapid (radius width leftRate rightRate rate_left rate_right mean_order price_order)
set_option maxHeartbeats 43000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {b : Policy} {q : Quote} {p : Parameters} {s i j k K r R0 d D u h C E F n m0 : ℕ}

def Strict (b : Policy) (q : Quote) (k r d u h C E F : ℕ) : Prop :=
  1000000000*k*q.l + 100000000000*q.p +
    Saving.Hard.Price.scale*(200000*q.j*(d+r+300)+2500000*q.j^2+(80000+2*b.Q*b.Y)*u+
      1000*b.Q*E+2500000+1000*(4000-b.Q)*C+10000000*F) <
  1000000000*k*Saving.Hard.Price.scale + Saving.Hard.Price.scale*(200000*q.j*h)

def cost (r t : ℕ) := thousand (Calc.charge r (r+t))+1

def Region (b : Policy) (q : Quote) (K r R0 D : ℕ) : Prop :=
  35 ≤ q.m ∧ q.m ≤ 104 ∧ 0 < r ∧
  Strict b q K R0 (25*D) (leftRate r) (rightRate R0) (cost r b.A) (cost r b.Y) (cost r 8000)

instance (b : Policy) (q : Quote) (K r R0 D : ℕ) : Decidable (Region b q K r R0 D) := by
  unfold Region Strict
  infer_instance

private theorem pt_mono {a b : ℕ} (h : a ≤ b) : pt a ≤ pt b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem scalar (hb : Facts b) (hm : Strict b q k r d u h C E F) :
    0 < (1-asDyadic q.l)*floorV k-asDyadic q.p-
      0.08*((q.j:ℝ)/40)*(pt d+0.025-(pt h-pt (r+275)))-
      0.04*((q.j:ℝ)/40)^2-
      (slope b*pt u+Q b*pt E+0.000025+(0.04-Q b)*pt C+0.10*pt F) := by
  have he : b.Q ≤ 4000 := by
    have h := hb.hq
    unfold Q at h
    exact_mod_cast (show (b.Q:ℝ) ≤ 4000 by linarith only [h])
  have hn := Nat.cast_lt (α:=ℝ) |>.mpr hm
  unfold asDyadic floorV pt slope Q offset
  norm_num [Saving.Hard.Price.scale,Nat.cast_sub he] at hn
  push_cast
  linarith only [hn]

private theorem cost_le (hp : p.σ=5) (hr : 0 < r) (t : ℕ) :
    rightEffort p (pt r) (pt t) ≤ pt (cost r t) :=
  (Calc.charge_upper hp hr (Nat.le_add_right r t)
    (show pt r+pt t=pt (r+t) by unfold pt;push_cast;ring)).trans (round_up _).le

theorem uniform (hp : p.σ=5) (hb : Facts b) (hr : 0 < r) (hR : r ≤ R0)
    (hd : b.L ≤ d) (hk : k < b.K) :
    Saving.Aupper p (pt R0) (((k:ℝ)+1)/100) (savedCeil false (((k:ℝ)+1)/100)
      ((d:ℝ)/40) (entry b)) ≤
      slope b*pt (leftRate r)+Q b*pt (cost r b.Y)+0.000025+
        (0.04-Q b)*pt (cost r b.A)+0.10*pt (cost r 8000) := by
  have hy := (mean_order hp (pt_mono hR)).trans (rate_left hp hr)
  have hs (t : ℕ) := (price_order hp (pt_mono hR)
     (show 0 ≤ pt t by unfold pt; positivity) le_rfl).trans (cost_le hp hr t)
  have he := hs b.Y
  have hx := hs b.A
  have hf := hs 8000
  change rightEffort p (pt R0) (offset b) ≤ pt (cost r b.Y) at he
  rw [show pt 8000=8 by norm_num [pt]] at hf
  change rightEffort p (pt R0) (a b) ≤ pt (cost r b.A) at hx
  exact (average hp hb hd hk (pt R0)).trans
    (add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hy (slope_pos b))
      (mul_le_mul_of_nonneg_left he (by unfold Q;positivity)))
      le_rfl) (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb.hq)))
      (mul_le_mul_of_nonneg_left hf (by norm_num)))

theorem reject (hp : p.σ=5) (hb : Facts b) (hq : Good q) (h : Region b q K r R0 D)
    (hij : j+2 ≤ i) (hi : i ≤ 416)
    (hr₁ : r ≤ radius s j) (hr₂ : radius s j ≤ R0)
    (hlo : b.L ≤ i-j) (hhi : i-j ≤ D)
    (hk₁ : K ≤ k) (hk : k ≤ q.k) (hpr : k < b.K) :
    ¬RowsLower.Bills p s i j k q.m := by
  intro hn
  obtain ⟨hm,hM,hr₀,ht⟩ := h
  have hij' : j ≤ i := by omega
  obtain ⟨Y,hbill⟩ := hn _ _ hlo (Or.inl le_rfl : RowsLower.Enough q.m b.L k q.m)
  have hg' : (q.m:ℝ)/10 ≤ (q.m:ℝ)/10 := le_rfl
  have h₁ : 3.5 ≤ (q.m:ℝ)/10 := by
    have hx : (35:ℝ) ≤ q.m := by exact_mod_cast hm
    linarith only [hx]
  have h₂ : (q.m:ℝ)/10 ≤ 10.4 := by
    have hx : (q.m:ℝ) ≤ 104 := by exact_mod_cast hM
    linarith only [hx]
  have h₃ : floorV k+0.01 ≤ ((q.k:ℝ)+1)/100 := by
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hk
    unfold floorV
    linarith only [hx]
  have h₅ : false = true → floorV k+0.01 ≤ 0.35 := by simp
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
  have hs := hbill hd₁ hd₂ h₅
  rw [hd,hf] at hs
  rw [hf] at hh₂
  have hlim := (hs _ (usable hb hlo hpr _)).2 h₁ h₂ _ _
    ht₁ ht₂ hb₁ hb₂ hb₃ H W hh₁ hh₂
  rw [hr,hr'] at hlim
  have hav := uniform hp hb hr₀ hr₁ hlo hpr
  rw [he] at hav hlim
  have hu := mean_order hp (pt_mono (Nat.add_le_add_right hr₂ 275))
  have hs' := sub_le_sub_left (rate_right hp R0) 0
  have hd₃ : pt (width i j) ≤ pt (25*D) := pt_mono (Nat.mul_le_mul_left 25 hhi)
  have hm₁ : pt (width i j)+0.025-(Calc.rate p (pt (radius s j+275))-pt (radius s j+275)) ≤
      pt (25*D)+0.025-(pt (rightRate R0)-pt (R0+275)) := by
    linarith only [hd₃,hu,hs']
  have ho := mul_le_mul_of_nonneg_left hm₁
    (show 0 ≤ 0.08*((q.j:ℝ)/40) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (show floorV K ≤ floorV k from div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁) (by norm_num))
    (sub_nonneg.mpr hb₃)
  unfold Calc.rate at ho
  linarith only [hlim,hav,ho,hpay,hv,scalar hb ht]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsDebit
end

/- Signed -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsDebit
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
  hd : 36 ≤ i-j
  hD : i-j ≤ 165
  cap : 400*k+(i-j)*(i-j)<C+(j+1)*(j+1)
  load : 16000 < 100*(i-j+1)+82*(j+1)
  strong : i-j ≤ 60 → 16000 < 100*(i-j+1)+80*(j+1)
  bills : ∀ d J n, d ≤ i-j → J ≤ j → Authorize C G J d k n → RowsLower.Bills p s i j k n

theorem distance42 {T : ℝ → ℝ} {x q u : ℝ}
    (hc : Candidate T (R (p.fit T)) x q u) (hd : 4.11 < u-x)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hr : R (p.fit T) u < 0.42)
    (hg : 4.0 < u-x-Saving.Near.rate q*q) :
    0.9 < u-(x+q) := by
  rcases le_total q 3.875 with h|h
  · unfold Saving.Near.rate at hg
    split at hg <;> linarith
  have h₀ : 0 ≤ R (p.fit T) x := integral_nonneg fun _ => sq_nonneg _
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.875) h 2
  by_contra! hu
  have h₂ : 0 ≤ 0.9+(u-(x+q)) := by linarith only [hd,hq.2]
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
    (hD : 0.9 < U-(x+q))
    (hl : 4.0 < U-x-Saving.Near.rate q*q)
    (hg : (G:ℝ)/10 ≤ U-leftSignal T (x+q)) : Conditions p s i j k C G := by
  have hd₀ := hh.dCell
  unfold floorD node at hd₀
  have hq := hh.qCell
  unfold node at hq
  have hd : 36 ≤ i-j := by
    have h : j+35 < i := by
      exact_mod_cast (show (j:ℝ)+35 < i by linarith only [hD,hd₀.2])
    omega
  have hL : 16000 < 100*(i-j+1)+82*(j+1) := by
    have h : 4.0 < U-(x+q)+0.82*q := by
      unfold Saving.Near.rate at hl
      split at hl <;> linarith only [hl,ho.lower]
    have he : (16000:ℝ) < 100*(((i-j:ℕ):ℝ)+1)+82*((j:ℝ)+1) := by
      rw [Nat.cast_sub hij]
      linarith only [h,hd₀.2,hq.2]
    exact_mod_cast he
  have hS (h : i-j ≤ 60) : 16000 < 100*(i-j+1)+80*(j+1) := by
    have h' : ((i-j:ℕ):ℝ) ≤ 60 := by exact_mod_cast h
    rw [Nat.cast_sub hij] at h'
    have he : (16000:ℝ) < 100*(((i-j:ℕ):ℝ)+1)+80*((j:ℝ)+1) := by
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
  J ≤ 109 ∨ C+J*J ≤ 400*k+L*L ∨ 100*(D+1)+82*J ≤ 16000 ∨
    (D ≤ 60 ∧ 100*(D+1)+80*J ≤ 16000)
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

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsDebit

end
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsOuterOrders.outer40_41_40
private theorem trial0 : blockTotal (blockTerm 40 76514219867785101312 710) 142 = 2736022573707650509003009463705 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 40 76514219867785101312 710) (142+x)) 142 = 51582120525853626785116047332641 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 40 76514219867785101312 710) (284+x)) 142 = 589442714635731592586449390181365 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 40 76514219867785101312 710) (426+x)) 142 = 3514286140346403496169734621759477 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 40 76514219867785101312 710) (568+x)) 142 = 4284513227774029956764100917049075 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (0+x)) 100 = 37497474116473048979040073778079865675252171518622837923491 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (0+x)) (100+x)) 100 = 566522634265630023966039078058594027686765846996671295697487 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (0+x)) (200+x)) 100 = 6769762476415286966863942600403831702601916934566065890235395 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (0+x)) (300+x)) 100 = 64554106262176704379833825886768691055241164812609587831794104 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (0+x)) (400+x)) 100 = 499641150320307127578931409640188614666315718431002119946246490 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (500+x)) 100 = 3258294784617782807912612814370922488555833023803489466453792926 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (500+x)) (100+x)) 100 = 19948199503797725156871923853275461891542649351653952706191690892 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (500+x)) (200+x)) 100 = 108396344747752369040348914189352889643034980636968580706298364759 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (500+x)) (300+x)) 100 = 48568530349005823422841763444769239448206597105650011675008230928 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (500+x)) (400+x)) 100 = 8655573217791190942410552920296054891275463577571546937737377840 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (1000+x)) 100 = 1206040244194783067176994622788639148604674813510537413002933362 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (1000+x)) (100+x)) 100 = 132601228280133906079194607920916956455515300198574734397358883 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (1000+x)) (200+x)) 100 = 11418705442061468199765050255778388229489161820463619631285754 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (1000+x)) (300+x)) 100 = 768925610851562816111097815901017234932264373796122924208465 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (1000+x)) (400+x)) 100 = 40472201237634043339132514141835993481943733935393283713737 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (1500+x)) 100 = 1664677967320703854836299288706558879857096888202519426718 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (1500+x)) (100+x)) 100 = 53495330834391753684204273029475769508489747114391224275 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (1500+x)) (200+x)) 100 = 1342856249213836908416368238320805616568166861558419348 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (1500+x)) (300+x)) 100 = 26326325024183711910537018940920337776100197130342205 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 40 1037629354146162432 40 760 (fun _ => (710,76514219867785101312))) (1500+x)) (400+x)) 100 = 403014457504540025539147116057405502628410283320064 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsOuterOrders.outer40_41_40
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsOuterOrders.outer41_41_39
private theorem trial0 : blockTotal (blockTerm 41 82473464912770514944 700) 140 = 2743603364316526372272929551375 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 41 82473464912770514944 700) (140+x)) 140 = 50106513911312700809710931729340 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 41 82473464912770514944 700) (280+x)) 140 = 562953081875682023607070917561971 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 41 82473464912770514944 700) (420+x)) 140 = 3394291134491978998716620215278818 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 41 82473464912770514944 700) (560+x)) 140 = 4396766401784310865132313413437362 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (0+x)) 100 = 41199896912096680622548504478770802776385166362556467112008 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (0+x)) (100+x)) 100 = 616116143734698922056620744319715829593066910402072522207785 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (0+x)) (200+x)) 100 = 7295349609729240630926855023520857349565621708226491115759873 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (0+x)) (300+x)) 100 = 69055443127226345283326106640431614078828576281078125028755939 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (0+x)) (400+x)) 100 = 532255996851592182163782800227380974431911955185733373805241020 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (500+x)) 100 = 3480582483039087430261262171854314405270648895598068925840681625 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (500+x)) (100+x)) 100 = 21868162054910030937198771201475328798912904986031384083541323514 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (500+x)) (200+x)) 100 = 106673548213973358544196233440128342809707380932066401488963835747 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (500+x)) (300+x)) 100 = 39949496748371898529079637741147299577468921039692329590290211450 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (500+x)) (400+x)) 100 = 6741745490066101563627189596655761298810487604213541240530311714 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (1000+x)) 100 = 895242160789452385005066391251131288662722791534922431599228864 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (1000+x)) (100+x)) 100 = 93740169329617395506361779459878131495408668645099833815630717 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (1000+x)) (200+x)) 100 = 7685124325010512841792985159861346029244778978089893277099781 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (1000+x)) (300+x)) 100 = 492638894498171970149316736991004954155288758230002138784418 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (1000+x)) (400+x)) 100 = 24682481141456191587292840207080794856133873559469821277909 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (1500+x)) 100 = 966343618167024955393376509497580140590457336742815310694 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (1500+x)) (100+x)) 100 = 29557620313836313008565917145411293750387555606480892692 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (1500+x)) (200+x)) 100 = 706185658376596582481876046887090126457424928863928505 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (1500+x)) (300+x)) 100 = 13176486300290778954286034721031049824459095700423406 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 41 1037629354146162432 39 749 (fun _ => (700,82473464912770514944))) (1500+x)) (400+x)) 100 = 191970715316999409966333550936190480543745808569055 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsOuterOrders.outer41_41_39
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsOuterOrders.outer40_38_40
private theorem trial0 : blockTotal (blockTerm 40 65856399350145826816 710) 142 = 2736000369744023453007358121055 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 40 65856399350145826816 710) (142+x)) 142 = 51575352837332663619903626633037 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 40 65856399350145826816 710) (284+x)) 142 = 588217850489607714731853015944740 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 40 65856399350145826816 710) (426+x)) 142 = 3419644609532832939103260182262578 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 40 65856399350145826816 710) (568+x)) 142 = 3764137393890571102622778211865941 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (0+x)) 100 = 37475578068811849665520808258627936668095293335631127689402 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (0+x)) (100+x)) 100 = 565971487791402657514526006847172946423296050893437010852868 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (0+x)) (200+x)) 100 = 6758663708451607269997535896384858925647971186016314575868485 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (0+x)) (300+x)) 100 = 64372093974607369349616118928746538395678190488151919830998054 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (0+x)) (400+x)) 100 = 497125271357301694350190632665186390421027365674998111897323597 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (500+x)) 100 = 3226653932478281941778242419156324106845587179051963376651600367 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (500+x)) (100+x)) 100 = 19493808144724303518025864261898112345478390753868212315951525189 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (500+x)) (200+x)) 100 = 97917761651793968999434045587091465071881630073869498752679179248 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (500+x)) (300+x)) 100 = 41563897396601997499790267558003397464120452427639674962091520132 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (500+x)) (400+x)) 100 = 7434291489171578131043111080814435840566161895930391574668983078 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (1000+x)) 100 = 1037632421338319876042204549466319481195995339477409371710233595 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (1000+x)) (100+x)) 100 = 114123537086451301014677182242820940703143039193696482458339911 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (1000+x)) (200+x)) 100 = 9828074941179421921219031511562383215728820588948540877342013 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (1000+x)) (300+x)) 100 = 661819469089620150889769007891879108463809161329812187195862 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (1000+x)) (400+x)) 100 = 34834739413625585671766049771944473543422635473632707800115 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (1500+x)) 100 = 1432801564136369920833776418627644624488039400723631778201 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (1500+x)) (100+x)) 100 = 46043857769261830684461963574509643490734571966248848038 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (1500+x)) (200+x)) 100 = 1155807084259455680330653811896309579492806589940271321 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (1500+x)) (300+x)) 100 = 22659277936565205727083889238940236384361407593151157 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 40 1060687784238299392 40 760 (fun _ => (710,65856399350145826816))) (1500+x)) (400+x)) 100 = 346877758185183463383396274563816899173884322764033 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsOuterOrders.outer40_38_40
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsOuterOrders.outer40_36_40
private theorem trial0 : blockTotal (blockTerm 40 82473464912770514944 695) 139 = 2551012471556316673343867723614 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 40 82473464912770514944 695) (139+x)) 139 = 45837488861365747549760884869997 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 40 82473464912770514944 695) (278+x)) 139 = 509031517583422815928212123863012 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 40 82473464912770514944 695) (417+x)) 139 = 3012582852677510592739564366926533 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 40 82473464912770514944 695) (556+x)) 139 = 3841997423177493977075659483121671 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (0+x)) 100 = 37544408675460384214492224534744661231177430534238484293071 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (0+x)) (100+x)) 100 = 567705497418348505487904711520322120433760295473245239226909 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (0+x)) (200+x)) 100 = 6793633563586318393274656226597633330762263166464543767847715 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (0+x)) (300+x)) 100 = 64947072349648937795752624090297818179231550561781455050463603 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (0+x)) (400+x)) 100 = 505112471067109663715119318551198849134341614224683741316419876 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (500+x)) 100 = 3328192062738993359937169385376875092229022384667679282840211760 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (500+x)) (100+x)) 100 = 21000372590205792678524877837552091774691382705247161693408147983 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (500+x)) (200+x)) 100 = 101176959953402098841915339252579659120620328513699117660465769846 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (500+x)) (300+x)) 100 = 38891459276078932185970307401523930116410804246709538999726527090 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (500+x)) (400+x)) 100 = 6901972469715036010896792509544247983369798830705363043467957778 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (1000+x)) 100 = 962706107236541851300127187884136665621140042153565093154547279 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (1000+x)) (100+x)) 100 = 105877698008157916107692611866630177375265060683379365798462569 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (1000+x)) (200+x)) 100 = 9117933346145078870255605330927529325911774454665527118438703 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (1000+x)) (300+x)) 100 = 613998691714688429871128784941924940239339824065824809602161 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (1000+x)) (400+x)) 100 = 32317702438796544500635522366832963199600922161108619031524 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (1500+x)) 100 = 1329272317204231635229978161725517801501731135428560151502 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (1500+x)) (100+x)) 100 = 42716889125143769748214062649361845867501824558001379891 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (1500+x)) (200+x)) 100 = 1072292493852579631757281610711761032503747946238404749 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (1500+x)) (300+x)) 100 = 21021997510498900802871929948927196390661515869268803 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 40 991512493961888512 40 748 (fun _ => (695,82473464912770514944))) (1500+x)) (400+x)) 100 = 321813580709166837502581606281911738211777019856470 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsOuterOrders.outer40_36_40
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsOuterOrders.outer41_35_36
private theorem trial0 : blockTotal (blockTerm 41 76514219867785101312 690) 138 = 2618132083502615691287169678093 := by decide +kernel
private theorem trial1 : blockTotal (fun x => (blockTerm 41 76514219867785101312 690) (138+x)) 138 = 46293675330625906037453364687236 := by decide +kernel
private theorem trial2 : blockTotal (fun x => (blockTerm 41 76514219867785101312 690) (276+x)) 138 = 509398931156560533903850412626241 := by decide +kernel
private theorem trial3 : blockTotal (fun x => (blockTerm 41 76514219867785101312 690) (414+x)) 138 = 2996799198902030951980324419706811 := by decide +kernel
private theorem trial4 : blockTotal (fun x => (blockTerm 41 76514219867785101312 690) (552+x)) 138 = 3679071692832966911919572480661173 := by decide +kernel
private theorem row00 : blockTotal (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (0+x)) 100 = 53963081322818660629776684474049098681697650649591039566095 := by decide +kernel
private theorem row01 : blockTotal (fun x => (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (0+x)) (100+x)) 100 = 781522345125427431769400104019645176738264350730233030599183 := by decide +kernel
private theorem row02 : blockTotal (fun x => (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (0+x)) (200+x)) 100 = 8980081618694819173178760438565656657895626799145603077661457 := by decide +kernel
private theorem row03 : blockTotal (fun x => (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (0+x)) (300+x)) 100 = 82727748257454691954364866917957100612002830433222339153919972 := by decide +kernel
private theorem row04 : blockTotal (fun x => (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (0+x)) (400+x)) 100 = 623406487794807123313958899966480450342663219247652481819783248 := by decide +kernel
private theorem row10 : blockTotal (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (500+x)) 100 = 4020433408730219754233494572634533205579216136371617253389848855 := by decide +kernel
private theorem row11 : blockTotal (fun x => (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (500+x)) (100+x)) 100 = 25601801545895591200863162734473258729480352011853100488141992206 := by decide +kernel
private theorem row12 : blockTotal (fun x => (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (500+x)) (200+x)) 100 = 93490484092219985995987234349024808723835965916976391818189405860 := by decide +kernel
private theorem row13 : blockTotal (fun x => (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (500+x)) (300+x)) 100 = 27563412165268600031232999183879042127103806739156796619832280878 := by decide +kernel
private theorem row14 : blockTotal (fun x => (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (500+x)) (400+x)) 100 = 4652513325609501980085952868687619220815966623053873529006220331 := by decide +kernel
private theorem row20 : blockTotal (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (1000+x)) 100 = 619130650540137640181928823816897229302037750067403363560315277 := by decide +kernel
private theorem row21 : blockTotal (fun x => (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (1000+x)) (100+x)) 100 = 64857558966259583184921788403990694393916371168806078557466733 := by decide +kernel
private theorem row22 : blockTotal (fun x => (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (1000+x)) (200+x)) 100 = 5317610319727236058319194001187518245668329614565000322682399 := by decide +kernel
private theorem row23 : blockTotal (fun x => (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (1000+x)) (300+x)) 100 = 340877822882283105306670157822592882080127376761557083113717 := by decide +kernel
private theorem row24 : blockTotal (fun x => (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (1000+x)) (400+x)) 100 = 17078883530737095772935064397214424473430405326283221648323 := by decide +kernel
private theorem row30 : blockTotal (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (1500+x)) 100 = 668655357120435758917264953083960695258153232333617178856 := by decide +kernel
private theorem row31 : blockTotal (fun x => (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (1500+x)) (100+x)) 100 = 20452209022464503333295167880320536426312699398425663499 := by decide +kernel
private theorem row32 : blockTotal (fun x => (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (1500+x)) (200+x)) 100 = 488640715614067172877952592455496799359461577046335646 := by decide +kernel
private theorem row33 : blockTotal (fun x => (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (1500+x)) (300+x)) 100 = 9117386655348519632334703113271408053775917795760624 := by decide +kernel
private theorem row34 : blockTotal (fun x => (fun x => (spread 41 1152921504606847232 36 739 (fun _ => (690,76514219867785101312))) (1500+x)) (400+x)) 100 = 132832926644233392977039799510773628960213678355711 := by decide +kernel
private theorem introTrial {m k w h v : Nat} (ht : blockTotal (blockTerm m w h) h = v)
    (hv : 2*(k+1)*Q < v) : trialOK m k w h := by
  unfold trialOK
  rw [ht]
  exact hv


end Wits.Gaussian.V14.Saving.Hard.Price.Acc.RowsOuterOrders.outer41_35_36
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsOuterPack
open Saving.Hard.Price Saving.Hard.Price.Acc
private theorem use_entries_Signed {q : Quote} {h : ℕ} (he : zCount q.tr = h)
    (ht : trialOK q.m q.k q.w h)
    (hp : Priced q.m q.l q.p q.j q.cut (fun _ => (h,q.w))) :
    trialOK q.m q.k q.w (zCount q.tr) ∧ Priced q.m q.l q.p q.j q.cut (fixed q) := by
  subst h
  exact ⟨ht,hp⟩


def outer40_41_40 : Quote := ⟨40,41,40,1037629354146162432,439842742844057601,760,346,82,76514219867785101312⟩
theorem outer40_41_40_ok : Good outer40_41_40 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Signed (q:=outer40_41_40) (h:=710) (by decide +kernel) Acc.RowsOuterOrders.outer40_41_40.trialOK_here Acc.RowsOuterOrders.outer40_41_40.pricing⟩

def outer41_41_39 : Quote := ⟨41,41,39,1037629354146162432,415794072924256782,749,349,80,82473464912770514944⟩
theorem outer41_41_39_ok : Good outer41_41_39 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Signed (q:=outer41_41_39) (h:=700) (by decide +kernel) Acc.RowsOuterOrders.outer41_41_39.trialOK_here Acc.RowsOuterOrders.outer41_41_39.pricing⟩

def outer40_38_40 : Quote := ⟨40,38,40,1060687784238299392,395151288678971488,760,340,82,65856399350145826816⟩
theorem outer40_38_40_ok : Good outer40_38_40 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Signed (q:=outer40_38_40) (h:=710) (by decide +kernel) Acc.RowsOuterOrders.outer40_38_40.trialOK_here Acc.RowsOuterOrders.outer40_38_40.pricing⟩

def outer40_36_40 : Quote := ⟨40,36,40,991512493961888512,398811145643151555,748,349,79,82473464912770514944⟩
theorem outer40_36_40_ok : Good outer40_36_40 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Signed (q:=outer40_36_40) (h:=695) (by decide +kernel) Acc.RowsOuterOrders.outer40_36_40.trialOK_here Acc.RowsOuterOrders.outer40_36_40.pricing⟩

def outer41_35_36 : Quote := ⟨41,35,36,1152921504606847232,361408745491733527,739,346,78,76514219867785101312⟩
theorem outer41_35_36_ok : Good outer41_35_36 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    use_entries_Signed (q:=outer41_35_36) (h:=690) (by decide +kernel) Acc.RowsOuterOrders.outer41_35_36.trialOK_here Acc.RowsOuterOrders.outer41_35_36.pricing⟩
end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsOuterPack

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsDebit
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Rows60Rapid Rows60Pack Rows40Pack Rows34Pack RowsOuterPack
set_option maxHeartbeats 130000000
set_option maxRecDepth 65000
set_option Elab.async false
set_option autoImplicit false


private def run35x0 : List Strip :=
   [⟨⟨36,36,4400,25,3637,275,25,81609,150⟩, 41, 147,
      [⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨42,36,5200,58,3077,754,174,182510,244⟩, 46, 141,
      [⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨47,36,6000,60,2667,900,300,332677,354⟩, 47, 140,
      [⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨48,36,6000,65,2667,975,325,319226,346⟩, 55, 130,
      [⟨outer40_36_40, outer40_36_40_ok, 13950⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨56,36,6800,75,2353,1275,525,452298,439⟩, 60, 123,
      [⟨outer40_36_40, outer40_36_40_ok, 14000⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨61,36,7600,72,2106,1368,648,657053,559⟩, 65, 114,
      [⟨outer40_36_40, outer40_36_40_ok, 13025⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 13475⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 14575⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨66,36,8000,77,2000,1540,770,712818,597⟩, 68, 110,
      [⟨outer40_36_40, outer40_36_40_ok, 12900⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 13300⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 14225⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨69,36,8000,85,2000,1700,850,650312,571⟩, 70, 111,
      [⟨outer40_36_40, outer40_36_40_ok, 12975⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 13475⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 14600⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨71,36,8000,90,2000,1800,900,613262,554⟩, 74, 112,
      [⟨outer41_35_36, outer41_35_36_ok, 13100⟩,
      ⟨outer41_35_36, outer41_35_36_ok, 13900⟩,
      ⟨outer41_35_36, outer41_35_36_ok, 15525⟩]⟩,
    ⟨⟨75,36,8800,83,1819,1826,996,847569,683⟩, 78, 115,
      [⟨outer41_35_36, outer41_35_36_ok, 12875⟩,
      ⟨outer41_35_36, outer41_35_36_ok, 12925⟩,
      ⟨outer41_35_36, outer41_35_36_ok, 13025⟩,
      ⟨outer41_35_36, outer41_35_36_ok, 13250⟩,
      ⟨outer41_35_36, outer41_35_36_ok, 13775⟩,
      ⟨outer41_35_36, outer41_35_36_ok, 15000⟩,
      ⟨outer41_35_36, outer41_35_36_ok, 15525⟩]⟩,
    ⟨⟨79,36,9200,84,1740,1932,1092,927784,731⟩, 83, 117,
      [⟨brief44_43_40, brief44_43_40_ok, 13400⟩,
      ⟨brief44_43_40, brief44_43_40_ok, 14425⟩,
      ⟨brief44_43_40, brief44_43_40_ok, 15525⟩]⟩,
    ⟨⟨84,36,9600,87,1667,2088,1218,983772,769⟩, 86, 121,
      [⟨lower46_42, lower46_42_ok, 15525⟩]⟩,
    ⟨⟨87,36,10000,86,1600,2150,1290,1091434,826⟩, 98, 123,
      [⟨lower47_35, lower47_35_ok, 15525⟩]⟩,
    ⟨⟨99,36,10800,94,1482,2538,1598,1151733,882⟩, 115, 131,
      [⟨high995, high995_ok, 15525⟩]⟩,
    ⟨⟨116,36,12000,101,1334,3030,2020,1271200,977⟩, 137, 145,
      [⟨high596, high596_ok, 15525⟩]⟩,
    ⟨⟨138,36,13600,107,1177,3638,2568,1448383,1110⟩, 159, 163,
      [⟨high646, high646_ok, 15525⟩]⟩]

private theorem run35x0_ok : Schedule 6400 40 35 0 4 36 run35x0 := by decide +kernel

theorem closed35x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 35 6400 40)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run35x0_ok h.hd


private def run35x5 : List Strip :=
   [⟨⟨36,36,4400,25,3637,275,25,81609,150⟩, 47, 140,
      [⟨outer40_36_40, outer40_36_40_ok, 16925⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 22775⟩]⟩,
    ⟨⟨48,36,6000,65,2667,975,325,319226,346⟩, 54, 131,
      [⟨outer40_36_40, outer40_36_40_ok, 18075⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 22775⟩]⟩,
    ⟨⟨55,36,6800,71,2353,1207,497,468946,447⟩, 64, 115,
      [⟨outer40_36_40, outer40_36_40_ok, 14975⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 17175⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 22775⟩]⟩,
    ⟨⟨65,36,8000,75,2000,1500,750,735745,607⟩, 71, 109,
      [⟨outer40_36_40, outer40_36_40_ok, 14475⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15625⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 18275⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 22775⟩]⟩,
    ⟨⟨72,36,8400,84,1905,1764,924,746557,627⟩, 76, 109,
      [⟨outer40_36_40, outer40_36_40_ok, 14100⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 14400⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15000⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 16225⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 18775⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 22775⟩]⟩,
    ⟨⟨77,36,8800,87,1819,1914,1044,802135,665⟩, 79, 109,
      [⟨outer41_35_36, outer41_35_36_ok, 15425⟩,
      ⟨outer41_35_36, outer41_35_36_ok, 19050⟩,
      ⟨outer41_35_36, outer41_35_36_ok, 22775⟩]⟩,
    ⟨⟨80,36,9200,86,1740,1978,1118,903481,721⟩, 84, 109,
      [⟨outer41_35_36, outer41_35_36_ok, 14200⟩,
      ⟨outer41_35_36, outer41_35_36_ok, 14700⟩,
      ⟨outer41_35_36, outer41_35_36_ok, 15750⟩,
      ⟨outer41_35_36, outer41_35_36_ok, 18000⟩,
      ⟨outer41_35_36, outer41_35_36_ok, 22775⟩]⟩,
    ⟨⟨85,36,9600,89,1667,2136,1246,959393,759⟩, 88, 111,
      [⟨brief44_43_40, brief44_43_40_ok, 14825⟩,
      ⟨brief44_43_40, brief44_43_40_ok, 16375⟩,
      ⟨brief44_43_40, brief44_43_40_ok, 19300⟩,
      ⟨brief44_43_40, brief44_43_40_ok, 22775⟩]⟩,
    ⟨⟨89,36,10000,90,1600,2250,1350,1039759,807⟩, 91, 114,
      [⟨lower46_42, lower46_42_ok, 17500⟩,
      ⟨lower46_42, lower46_42_ok, 22775⟩]⟩,
    ⟨⟨92,36,10000,95,1600,2375,1425,969050,779⟩, 103, 116,
      [⟨lower47_35, lower47_35_ok, 18225⟩,
      ⟨lower47_35, lower47_35_ok, 22775⟩]⟩,
    ⟨⟨104,36,10800,101,1482,2727,1717,1036731,837⟩, 121, 126,
      [⟨high995, high995_ok, 19825⟩,
      ⟨high995, high995_ok, 22775⟩]⟩,
    ⟨⟨122,36,12400,103,1291,3193,2163,1303702,1005⟩, 143, 141,
      [⟨high596, high596_ok, 22775⟩]⟩,
    ⟨⟨144,36,14000,109,1143,3815,2725,1481513,1139⟩, 165, 161,
      [⟨high646, high646_ok, 22775⟩]⟩]

private theorem run35x5_ok : Schedule 8800 40 35 5 33 36 run35x5 := by decide +kernel

theorem closed35x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 35 8800 40)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run35x5_ok h.hd


private def run36x0 : List Strip :=
   [⟨⟨36,37,4000,1,4000,10,0,612010,392⟩, 41, 147,
      [⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨42,37,5200,58,3077,754,174,592577,439⟩, 47, 140,
      [⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨48,37,5600,81,2858,1134,324,624227,468⟩, 56, 128,
      [⟨outer40_36_40, outer40_36_40_ok, 14075⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨57,37,6800,78,2353,1326,546,958759,639⟩, 62, 118,
      [⟨outer40_36_40, outer40_36_40_ok, 13775⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨63,37,7200,87,2223,1566,696,982921,665⟩, 67, 112,
      [⟨outer40_36_40, outer40_36_40_ok, 13200⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 14225⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨68,37,7600,91,2106,1729,819,1038318,703⟩, 71, 112,
      [⟨outer40_36_40, outer40_36_40_ok, 13000⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 13475⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 14575⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨72,37,8000,92,2000,1840,920,1124107,750⟩, 74, 114,
      [⟨outer40_36_40, outer40_36_40_ok, 12950⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 13200⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 13750⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 14950⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨75,37,8000,100,2000,2000,1000,1037014,721⟩, 76, 116,
      [⟨outer40_36_40, outer40_36_40_ok, 12975⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 13175⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 13600⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 14475⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨77,37,8400,95,1905,1995,1045,1179504,787⟩, 77, 118,
      [⟨outer40_36_40, outer40_36_40_ok, 13100⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 13450⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 14175⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15525⟩]⟩,
    ⟨⟨78,37,8400,97,1905,2037,1067,1149532,777⟩, 82, 118,
      [⟨brief44_43_40, brief44_43_40_ok, 14150⟩,
      ⟨brief44_43_40, brief44_43_40_ok, 15525⟩]⟩,
    ⟨⟨83,37,8800,100,1819,2200,1200,1205179,814⟩, 95, 122,
      [⟨lower46_42, lower46_42_ok, 13400⟩,
      ⟨lower46_42, lower46_42_ok, 14175⟩,
      ⟨lower46_42, lower46_42_ok, 15525⟩]⟩,
    ⟨⟨96,37,10000,101,1600,2525,1515,1431483,946⟩, 114, 131,
      [⟨high994, high994_ok, 14725⟩,
      ⟨high994, high994_ok, 15525⟩]⟩,
    ⟨⟨115,37,11200,111,1429,3108,1998,1484596,1020⟩, 136, 145,
      [⟨high573, high573_ok, 15525⟩]⟩,
    ⟨⟨137,37,12800,115,1250,3680,2530,1656441,1152⟩, 158, 163,
      [⟨high646, high646_ok, 15525⟩]⟩]

private theorem run36x0_ok : Schedule 6400 40 36 0 4 36 run36x0 := by decide +kernel

theorem closed36x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 36 6400 40)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run36x0_ok h.hd


private def run36x5 : List Strip :=
   [⟨⟨36,37,4000,1,4000,10,0,612010,392⟩, 47, 140,
      [⟨outer40_36_40, outer40_36_40_ok, 17000⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 22775⟩]⟩,
    ⟨⟨48,37,5600,81,2858,1134,324,624227,468⟩, 58, 126,
      [⟨outer40_36_40, outer40_36_40_ok, 16750⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 22775⟩]⟩,
    ⟨⟨59,37,6800,85,2353,1445,595,897744,618⟩, 69, 109,
      [⟨outer40_36_40, outer40_36_40_ok, 14400⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15475⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 18100⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 22775⟩]⟩,
    ⟨⟨70,37,7600,97,2106,1843,873,981066,683⟩, 76, 109,
      [⟨outer40_36_40, outer40_36_40_ok, 14300⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15025⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 16550⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 19925⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 22775⟩]⟩,
    ⟨⟨77,37,8400,95,1905,1995,1045,1179504,787⟩, 80, 109,
      [⟨outer40_36_40, outer40_36_40_ok, 14150⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 14525⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15250⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 16675⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 19500⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 22775⟩]⟩,
    ⟨⟨81,37,8400,104,1905,2184,1144,1066238,749⟩, 82, 110,
      [⟨outer40_36_40, outer40_36_40_ok, 14125⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 14400⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 14925⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15875⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 17650⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 21050⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 22775⟩]⟩,
    ⟨⟨83,37,8800,100,1819,2200,1200,1205179,814⟩, 83, 111,
      [⟨outer40_36_40, outer40_36_40_ok, 14175⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 14475⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 15025⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 16050⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 17900⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 21300⟩,
      ⟨outer40_36_40, outer40_36_40_ok, 22775⟩]⟩,
    ⟨⟨84,37,8800,102,1819,2244,1224,1176537,805⟩, 88, 112,
      [⟨brief44_43_40, brief44_43_40_ok, 15350⟩,
      ⟨brief44_43_40, brief44_43_40_ok, 18025⟩,
      ⟨brief44_43_40, brief44_43_40_ok, 22775⟩]⟩,
    ⟨⟨89,37,9600,96,1667,2304,1344,1440079,930⟩, 97, 116,
      [⟨lower46_42, lower46_42_ok, 15825⟩,
      ⟨lower46_42, lower46_42_ok, 19250⟩,
      ⟨lower46_42, lower46_42_ok, 22775⟩]⟩,
    ⟨⟨98,37,10000,105,1600,2625,1575,1372122,927⟩, 107, 123,
      [⟨high983, high983_ok, 17400⟩,
      ⟨high983, high983_ok, 22775⟩]⟩,
    ⟨⟨108,37,10800,107,1482,2889,1819,1483724,1001⟩, 121, 131,
      [⟨high541, high541_ok, 22775⟩]⟩,
    ⟨⟨122,37,11600,114,1380,3306,2166,1488442,1039⟩, 143, 143,
      [⟨high596, high596_ok, 22775⟩]⟩,
    ⟨⟨144,37,13200,118,1213,3894,2714,1662892,1171⟩, 165, 162,
      [⟨high646, high646_ok, 22775⟩]⟩]

private theorem run36x5_ok : Schedule 8800 40 36 5 33 36 run36x5 := by decide +kernel

theorem closed36x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 36 8800 40)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run36x5_ok h.hd


private def run37x0 : List Strip :=
   [⟨⟨36,38,4000,1,4000,10,0,1612010,635⟩, 39, 150,
      [⟨outer40_38_40, outer40_38_40_ok, 15525⟩]⟩,
    ⟨⟨40,38,4400,61,3637,671,61,857890,486⟩, 44, 143,
      [⟨outer40_38_40, outer40_38_40_ok, 15525⟩]⟩,
    ⟨⟨45,38,5200,83,3077,1079,249,1157810,614⟩, 47, 140,
      [⟨outer40_38_40, outer40_38_40_ok, 15525⟩]⟩,
    ⟨⟨48,38,5600,81,2858,1134,324,1283832,671⟩, 54, 131,
      [⟨outer40_38_40, outer40_38_40_ok, 14525⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 15525⟩]⟩,
    ⟨⟨55,38,6000,100,2667,1500,500,1249317,685⟩, 61, 119,
      [⟨outer40_38_40, outer40_38_40_ok, 13325⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 14275⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 15525⟩]⟩,
    ⟨⟨62,38,6800,96,2353,1632,672,1474642,792⟩, 66, 113,
      [⟨outer40_38_40, outer40_38_40_ok, 13000⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 13450⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 14550⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 15525⟩]⟩,
    ⟨⟨67,38,7200,100,2223,1800,800,1524585,829⟩, 69, 113,
      [⟨outer40_38_40, outer40_38_40_ok, 13125⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 13850⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 15525⟩]⟩,
    ⟨⟨70,38,7600,97,2106,1843,873,1660405,888⟩, 72, 115,
      [⟨outer40_38_40, outer40_38_40_ok, 12875⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 12950⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 13100⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 13400⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 14100⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 15525⟩]⟩,
    ⟨⟨73,38,8000,95,2000,1900,950,1799211,949⟩, 74, 117,
      [⟨outer41_41_39, outer41_41_39_ok, 12925⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 12975⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 13075⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 13300⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 13800⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 14900⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 15525⟩]⟩,
    ⟨⟨75,38,8000,100,2000,2000,1000,1709471,925⟩, 76, 118,
      [⟨brief43_47_40, brief43_47_40_ok, 13325⟩,
      ⟨brief43_47_40, brief43_47_40_ok, 14200⟩,
      ⟨brief43_47_40, brief43_47_40_ok, 15525⟩]⟩,
    ⟨⟨77,38,8000,105,2000,2100,1050,1626444,902⟩, 81, 119,
      [⟨brief44_43_40, brief44_43_40_ok, 14850⟩,
      ⟨brief44_43_40, brief44_43_40_ok, 15525⟩]⟩,
    ⟨⟨82,38,8400,106,1905,2226,1166,1678112,939⟩, 94, 122,
      [⟨lower46_42, lower46_42_ok, 14000⟩,
      ⟨lower46_42, lower46_42_ok, 15525⟩]⟩,
    ⟨⟨95,38,9600,107,1667,2568,1498,1912308,1072⟩, 113, 132,
      [⟨high994, high994_ok, 15525⟩]⟩,
    ⟨⟨114,38,10800,116,1482,3132,1972,1925454,1140⟩, 135, 146,
      [⟨high573, high573_ok, 15525⟩]⟩,
    ⟨⟨136,38,12400,120,1291,3720,2520,2079684,1270⟩, 157, 164,
      [⟨high650, high650_ok, 15525⟩]⟩]

private theorem run37x0_ok : Schedule 6400 40 37 0 4 36 run37x0 := by decide +kernel

theorem closed37x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 37 6400 40)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run37x0_ok h.hd


private def run37x5 : List Strip :=
   [⟨⟨36,38,4000,1,4000,10,0,1612010,635⟩, 45, 142,
      [⟨outer40_38_40, outer40_38_40_ok, 16875⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 22775⟩]⟩,
    ⟨⟨46,38,5200,91,3077,1183,273,1106385,600⟩, 47, 140,
      [⟨outer40_38_40, outer40_38_40_ok, 22325⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 22775⟩]⟩,
    ⟨⟨48,38,5200,108,3077,1404,324,1030498,579⟩, 60, 123,
      [⟨outer40_38_40, outer40_38_40_ok, 15250⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 17875⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 22775⟩]⟩,
    ⟨⟨61,38,6400,108,2500,1728,648,1263307,711⟩, 69, 109,
      [⟨outer40_38_40, outer40_38_40_ok, 14450⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 15625⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 18500⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 22775⟩]⟩,
    ⟨⟨70,38,7600,97,2106,1843,873,1660405,888⟩, 75, 109,
      [⟨outer40_38_40, outer40_38_40_ok, 14250⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 14875⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 16175⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 19075⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 22775⟩]⟩,
    ⟨⟨76,38,8000,102,2000,2040,1020,1667185,914⟩, 79, 109,
      [⟨outer41_41_39, outer41_41_39_ok, 14025⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 14175⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 14450⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 15025⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 16200⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 18650⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 22775⟩]⟩,
    ⟨⟨80,38,8400,102,1905,2142,1122,1759414,962⟩, 82, 111,
      [⟨brief43_47_40, brief43_47_40_ok, 14350⟩,
      ⟨brief43_47_40, brief43_47_40_ok, 15025⟩,
      ⟨brief43_47_40, brief43_47_40_ok, 16325⟩,
      ⟨brief43_47_40, brief43_47_40_ok, 18875⟩,
      ⟨brief43_47_40, brief43_47_40_ok, 22775⟩]⟩,
    ⟨⟨83,38,8400,109,1905,2289,1199,1639595,928⟩, 87, 113,
      [⟨brief44_43_40, brief44_43_40_ok, 16200⟩,
      ⟨brief44_43_40, brief44_43_40_ok, 21050⟩,
      ⟨brief44_43_40, brief44_43_40_ok, 22775⟩]⟩,
    ⟨⟨88,38,8800,110,1819,2420,1320,1692318,965⟩, 99, 117,
      [⟨lower46_42, lower46_42_ok, 15550⟩,
      ⟨lower46_42, lower46_42_ok, 18375⟩,
      ⟨lower46_42, lower46_42_ok, 22775⟩]⟩,
    ⟨⟨100,38,9600,116,1667,2784,1624,1728612,1019⟩, 120, 126,
      [⟨high994, high994_ok, 16400⟩,
      ⟨high994, high994_ok, 21175⟩,
      ⟨high994, high994_ok, 22775⟩]⟩,
    ⟨⟨121,38,11200,119,1429,3332,2142,1914452,1158⟩, 142, 143,
      [⟨high573, high573_ok, 22775⟩]⟩,
    ⟨⟨143,38,12400,128,1291,3968,2688,1877758,1207⟩, 164, 162,
      [⟨high650, high650_ok, 22775⟩]⟩]

private theorem run37x5_ok : Schedule 8800 40 37 5 33 36 run37x5 := by decide +kernel

theorem closed37x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 37 8800 40)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run37x5_ok h.hd


private def run38x0 : List Strip :=
   [⟨⟨36,39,4000,1,4000,10,0,2612010,809⟩, 39, 150,
      [⟨outer40_38_40, outer40_38_40_ok, 15525⟩]⟩,
    ⟨⟨40,39,4400,66,3637,726,66,1910090,725⟩, 44, 143,
      [⟨outer40_38_40, outer40_38_40_ok, 15525⟩]⟩,
    ⟨⟨45,39,4800,122,3334,1464,244,1716170,718⟩, 47, 140,
      [⟨outer40_38_40, outer40_38_40_ok, 15525⟩]⟩,
    ⟨⟨48,39,5200,108,3077,1404,324,1833084,772⟩, 55, 130,
      [⟨outer40_38_40, outer40_38_40_ok, 14325⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 15525⟩]⟩,
    ⟨⟨56,39,6000,105,2667,1575,525,2024224,872⟩, 61, 119,
      [⟨outer40_38_40, outer40_38_40_ok, 13725⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 15525⟩]⟩,
    ⟨⟨62,39,6400,112,2500,1792,672,2006306,896⟩, 66, 113,
      [⟨outer40_38_40, outer40_38_40_ok, 13175⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 14100⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 15525⟩]⟩,
    ⟨⟨67,39,6800,114,2353,1938,798,2047914,933⟩, 70, 115,
      [⟨outer40_38_40, outer40_38_40_ok, 13125⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 13750⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 15250⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 15525⟩]⟩,
    ⟨⟨71,39,7200,112,2223,2016,896,2142908,982⟩, 73, 117,
      [⟨outer41_41_39, outer41_41_39_ok, 13100⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 13525⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 14500⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 15525⟩]⟩,
    ⟨⟨74,39,7600,108,2106,2052,972,2292225,1044⟩, 75, 119,
      [⟨brief43_47_40, brief43_47_40_ok, 13800⟩,
      ⟨brief43_47_40, brief43_47_40_ok, 15525⟩]⟩,
    ⟨⟨76,39,7600,113,2106,2147,1017,2185719,1019⟩, 84, 120,
      [⟨brief44_43_40, brief44_43_40_ok, 13975⟩,
      ⟨brief44_43_40, brief44_43_40_ok, 15525⟩]⟩,
    ⟨⟨85,39,8400,113,1905,2373,1243,2324389,1105⟩, 93, 126,
      [⟨lower46_42, lower46_42_ok, 15525⟩]⟩,
    ⟨⟨94,39,9200,113,1740,2599,1469,2463432,1190⟩, 111, 132,
      [⟨high994, high994_ok, 15525⟩]⟩,
    ⟨⟨112,39,10400,120,1539,3120,1920,2469142,1267⟩, 133, 146,
      [⟨high573, high573_ok, 15525⟩]⟩,
    ⟨⟨134,39,11600,130,1380,3770,2470,2357046,1307⟩, 155, 163,
      [⟨high650, high650_ok, 15525⟩]⟩]

private theorem run38x0_ok : Schedule 6400 40 38 0 4 36 run38x0 := by decide +kernel

theorem closed38x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 38 6400 40)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run38x0_ok h.hd


private def run38x5 : List Strip :=
   [⟨⟨36,39,4000,1,4000,10,0,2612010,809⟩, 45, 142,
      [⟨outer40_38_40, outer40_38_40_ok, 16800⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 22775⟩]⟩,
    ⟨⟨46,39,5200,90,3077,1170,270,1955914,798⟩, 47, 140,
      [⟨outer40_38_40, outer40_38_40_ok, 22575⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 22775⟩]⟩,
    ⟨⟨48,39,5200,108,3077,1404,324,1833084,772⟩, 57, 127,
      [⟨outer40_38_40, outer40_38_40_ok, 16975⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 22775⟩]⟩,
    ⟨⟨58,39,6000,115,2667,1725,575,1911177,847⟩, 67, 112,
      [⟨outer40_38_40, outer40_38_40_ok, 14900⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 17100⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 22775⟩]⟩,
    ⟨⟨68,39,7200,103,2223,1854,824,2310933,1020⟩, 74, 109,
      [⟨outer40_38_40, outer40_38_40_ok, 14450⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 15550⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 18075⟩,
      ⟨outer40_38_40, outer40_38_40_ok, 22775⟩]⟩,
    ⟨⟨75,39,7600,111,2106,2109,999,2238037,1031⟩, 78, 109,
      [⟨outer41_41_39, outer41_41_39_ok, 14500⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 15700⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 18325⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 22775⟩]⟩,
    ⟨⟨79,39,8000,110,2000,2200,1100,2333167,1081⟩, 81, 112,
      [⟨brief43_47_40, brief43_47_40_ok, 14975⟩,
      ⟨brief43_47_40, brief43_47_40_ok, 16925⟩,
      ⟨brief43_47_40, brief43_47_40_ok, 21175⟩,
      ⟨brief43_47_40, brief43_47_40_ok, 22775⟩]⟩,
    ⟨⟨82,39,8000,117,2000,2340,1170,2180657,1045⟩, 86, 114,
      [⟨brief44_43_40, brief44_43_40_ok, 16925⟩,
      ⟨brief44_43_40, brief44_43_40_ok, 22775⟩]⟩,
    ⟨⟨87,39,8400,118,1905,2478,1298,2227001,1082⟩, 98, 118,
      [⟨lower46_42, lower46_42_ok, 16325⟩,
      ⟨lower46_42, lower46_42_ok, 21150⟩,
      ⟨lower46_42, lower46_42_ok, 22775⟩]⟩,
    ⟨⟨99,39,9200,123,1740,2829,1599,2234313,1134⟩, 119, 127,
      [⟨high994, high994_ok, 17325⟩,
      ⟨high994, high994_ok, 22775⟩]⟩,
    ⟨⟨120,39,10800,125,1482,3375,2125,2397638,1272⟩, 141, 144,
      [⟨high573, high573_ok, 22775⟩]⟩,
    ⟨⟨142,39,12000,133,1334,3990,2660,2311215,1317⟩, 163, 162,
      [⟨high650, high650_ok, 22775⟩]⟩]

private theorem run38x5_ok : Schedule 8800 40 38 5 33 36 run38x5 := by decide +kernel

theorem closed38x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 38 8800 40)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run38x5_ok h.hd


private def run39x0 : List Strip :=
   [⟨⟨36,40,4000,1,4000,10,0,3612010,951⟩, 39, 150,
      [⟨outer40_41_40, outer40_41_40_ok, 14400⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨40,40,4400,124,3637,1364,124,3369450,963⟩, 44, 143,
      [⟨outer40_41_40, outer40_41_40_ok, 14200⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨45,40,4800,120,3334,1440,240,2692810,899⟩, 46, 141,
      [⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨47,40,5200,100,3077,1300,300,2932963,977⟩, 47, 140,
      [⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨48,40,5200,108,3077,1404,324,2848585,963⟩, 52, 133,
      [⟨outer40_41_40, outer40_41_40_ok, 14175⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨53,40,5600,112,2858,1568,448,2861017,1001⟩, 56, 128,
      [⟨outer40_41_40, outer40_41_40_ok, 13925⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨57,40,6000,110,2667,1650,550,2954871,1053⟩, 60, 123,
      [⟨outer40_41_40, outer40_41_40_ok, 13350⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 14100⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨61,40,6000,130,2667,1950,650,2663187,1000⟩, 63, 117,
      [⟨outer40_41_40, outer40_41_40_ok, 12975⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 13150⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 13550⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 14550⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨64,40,6400,120,2500,1920,720,2827347,1064⟩, 65, 115,
      [⟨outer40_41_40, outer40_41_40_ok, 12925⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 13075⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 13425⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 14275⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨66,40,6400,129,2500,2064,774,2692162,1038⟩, 66, 116,
      [⟨outer40_41_40, outer40_41_40_ok, 13100⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 13625⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 14850⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨67,40,6800,114,2353,1938,798,2993449,1128⟩, 70, 117,
      [⟨outer41_41_39, outer41_41_39_ok, 13325⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 14350⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 15525⟩]⟩,
    ⟨⟨71,40,7200,112,2223,2016,896,3088335,1179⟩, 74, 119,
      [⟨outer41_41_39, outer41_41_39_ok, 13025⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 13175⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 13525⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 14325⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 15525⟩]⟩,
    ⟨⟨75,40,7200,125,2223,2250,1000,2819385,1127⟩, 83, 121,
      [⟨brief44_43_40, brief44_43_40_ok, 14425⟩,
      ⟨brief44_43_40, brief44_43_40_ok, 15525⟩]⟩,
    ⟨⟨84,40,8000,122,2000,2440,1220,2948721,1215⟩, 93, 127,
      [⟨lower46_42, lower46_42_ok, 15525⟩]⟩,
    ⟨⟨94,40,8400,134,1905,2814,1474,2708427,1193⟩, 110, 134,
      [⟨high994, high994_ok, 15525⟩]⟩,
    ⟨⟨111,40,10000,126,1600,3150,1890,3036309,1378⟩, 132, 146,
      [⟨high560, high560_ok, 15525⟩]⟩,
    ⟨⟨133,40,11200,136,1429,3808,2448,2860110,1415⟩, 154, 163,
      [⟨high650, high650_ok, 15525⟩]⟩]

private theorem run39x0_ok : Schedule 6400 40 39 0 4 36 run39x0 := by decide +kernel

theorem closed39x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 39 6400 40)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run39x0_ok h.hd


private def run39x5 : List Strip :=
   [⟨⟨36,40,4000,1,4000,10,0,3612010,951⟩, 42, 146,
      [⟨outer40_41_40, outer40_41_40_ok, 16775⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨43,40,4400,193,3637,2123,193,2424921,817⟩, 47, 140,
      [⟨outer40_41_40, outer40_41_40_ok, 18675⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨48,40,5200,108,3077,1404,324,2848585,963⟩, 54, 131,
      [⟨outer40_41_40, outer40_41_40_ok, 16875⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨55,40,5600,125,2858,1750,500,2708791,974⟩, 63, 117,
      [⟨outer40_41_40, outer40_41_40_ok, 14525⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15475⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 17900⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨64,40,6400,120,2500,1920,720,2827347,1064⟩, 68, 110,
      [⟨outer40_41_40, outer40_41_40_ok, 14525⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15800⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 18925⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨69,40,6800,121,2353,2057,847,2853844,1102⟩, 72, 109,
      [⟨outer40_41_40, outer40_41_40_ok, 14175⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 14625⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15625⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 17875⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨73,40,7200,118,2223,2124,944,2949318,1152⟩, 76, 110,
      [⟨outer41_41_39, outer41_41_39_ok, 15075⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 17650⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 22775⟩]⟩,
    ⟨⟨77,40,7200,131,2223,2358,1048,2697526,1102⟩, 80, 112,
      [⟨outer41_41_39, outer41_41_39_ok, 14525⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 15600⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 17925⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 22775⟩]⟩,
    ⟨⟨81,40,8000,115,2000,2300,1150,3140267,1254⟩, 85, 115,
      [⟨brief44_43_40, brief44_43_40_ok, 17600⟩,
      ⟨brief44_43_40, brief44_43_40_ok, 22775⟩]⟩,
    ⟨⟨86,40,8000,127,2000,2540,1270,2830387,1190⟩, 97, 119,
      [⟨lower46_42, lower46_42_ok, 17025⟩,
      ⟨lower46_42, lower46_42_ok, 22775⟩]⟩,
    ⟨⟨98,40,9200,121,1740,2783,1573,3116801,1339⟩, 118, 128,
      [⟨high994, high994_ok, 18175⟩,
      ⟨high994, high994_ok, 22775⟩]⟩,
    ⟨⟨119,40,10400,131,1539,3406,2096,2936102,1382⟩, 140, 144,
      [⟨high560, high560_ok, 20825⟩,
      ⟨high560, high560_ok, 22775⟩]⟩,
    ⟨⟨141,40,11600,139,1380,4031,2641,2793063,1423⟩, 162, 163,
      [⟨high650, high650_ok, 22775⟩]⟩]

private theorem run39x5_ok : Schedule 8800 40 39 5 33 36 run39x5 := by decide +kernel

theorem closed39x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 39 8800 40)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run39x5_ok h.hd


private def run40x0 : List Strip :=
   [⟨⟨36,41,4000,1,4000,10,0,4612010,1074⟩, 39, 150,
      [⟨outer40_41_40, outer40_41_40_ok, 14450⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨40,41,4400,125,3637,1375,125,4375010,1097⟩, 44, 143,
      [⟨outer40_41_40, outer40_41_40_ok, 14250⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨45,41,4800,125,3334,1500,250,3851044,1075⟩, 46, 141,
      [⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨47,41,4800,150,3334,1800,300,3649479,1047⟩, 47, 140,
      [⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨48,41,5200,108,3077,1404,324,4042293,1147⟩, 52, 133,
      [⟨outer40_41_40, outer40_41_40_ok, 14000⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨53,41,5600,112,2858,1568,448,4024373,1187⟩, 57, 127,
      [⟨outer40_41_40, outer40_41_40_ok, 13400⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 14050⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨58,41,6000,115,2667,1725,575,4012918,1227⟩, 60, 123,
      [⟨outer40_41_40, outer40_41_40_ok, 13500⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 14675⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨61,41,6000,130,2667,1950,650,3735365,1184⟩, 63, 117,
      [⟨outer40_41_40, outer40_41_40_ok, 12950⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 13075⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 13375⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 14100⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨64,41,6400,120,2500,1920,720,3915773,1252⟩, 65, 117,
      [⟨outer40_41_40, outer40_41_40_ok, 13000⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 13225⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 13775⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15125⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨66,41,6400,129,2500,2064,774,3741217,1224⟩, 70, 118,
      [⟨outer41_41_39, outer41_41_39_ok, 13175⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 13775⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 15275⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 15525⟩]⟩,
    ⟨⟨71,41,6800,128,2353,2176,896,3751171,1263⟩, 74, 121,
      [⟨outer41_41_39, outer41_41_39_ok, 13175⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 13600⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 14575⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 15525⟩]⟩,
    ⟨⟨75,41,7200,125,2223,2250,1000,3844582,1316⟩, 80, 123,
      [⟨brief44_43_40, brief44_43_40_ok, 15525⟩]⟩,
    ⟨⟨81,41,7600,127,2106,2413,1143,3781919,1341⟩, 92, 127,
      [⟨lower46_42, lower46_42_ok, 15525⟩]⟩,
    ⟨⟨93,41,8400,131,1905,2751,1441,3686126,1392⟩, 109, 135,
      [⟨high994, high994_ok, 15525⟩]⟩,
    ⟨⟨110,41,10000,125,1600,3125,1875,4001841,1582⟩, 131, 147,
      [⟨high560, high560_ok, 15525⟩]⟩,
    ⟨⟨132,41,10800,142,1482,3834,2414,3410984,1518⟩, 153, 164,
      [⟨high650, high650_ok, 15525⟩]⟩]

private theorem run40x0_ok : Schedule 6400 40 40 0 4 36 run40x0 := by decide +kernel

theorem closed40x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 40 6400 40)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run40x0_ok h.hd


private def run40x5 : List Strip :=
   [⟨⟨36,41,4000,1,4000,10,0,4612010,1074⟩, 42, 146,
      [⟨outer40_41_40, outer40_41_40_ok, 16875⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨43,41,4400,193,3637,2123,193,3560983,990⟩, 47, 140,
      [⟨outer40_41_40, outer40_41_40_ok, 18475⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨48,41,5200,108,3077,1404,324,4042293,1147⟩, 54, 131,
      [⟨outer40_41_40, outer40_41_40_ok, 16700⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨55,41,5600,125,2858,1750,500,3827663,1158⟩, 63, 117,
      [⟨outer40_41_40, outer40_41_40_ok, 14475⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15275⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 17325⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨64,41,6400,120,2500,1920,720,3915773,1252⟩, 68, 110,
      [⟨outer40_41_40, outer40_41_40_ok, 14525⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15825⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 19075⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨69,41,6800,121,2353,2057,847,3918947,1291⟩, 72, 109,
      [⟨outer40_41_40, outer40_41_40_ok, 14225⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 14800⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 16100⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 19150⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨73,41,6800,135,2353,2295,945,3593425,1236⟩, 79, 111,
      [⟨outer41_41_39, outer41_41_39_ok, 14150⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 14475⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 15175⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 16725⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 20350⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 22775⟩]⟩,
    ⟨⟨80,41,7600,125,2106,2375,1125,3858824,1354⟩, 84, 116,
      [⟨brief44_43_40, brief44_43_40_ok, 18175⟩,
      ⟨brief44_43_40, brief44_43_40_ok, 22775⟩]⟩,
    ⟨⟨85,41,8000,125,2000,2500,1250,3876166,1393⟩, 97, 120,
      [⟨lower46_42, lower46_42_ok, 17200⟩,
      ⟨lower46_42, lower46_42_ok, 22775⟩]⟩,
    ⟨⟨98,41,8800,131,1819,2882,1572,3715215,1430⟩, 118, 129,
      [⟨high994, high994_ok, 18700⟩,
      ⟨high994, high994_ok, 22775⟩]⟩,
    ⟨⟨119,41,10000,140,1600,3500,2100,3472921,1474⟩, 139, 146,
      [⟨lower60_44, lower60_44_ok, 22775⟩]⟩,
    ⟨⟨140,41,11200,145,1429,4060,2610,3320810,1525⟩, 161, 163,
      [⟨high650, high650_ok, 22775⟩]⟩]

private theorem run40x5_ok : Schedule 8800 40 40 5 33 36 run40x5 := by decide +kernel

theorem closed40x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 40 8800 40)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run40x5_ok h.hd


private def run41x0 : List Strip :=
   [⟨⟨36,42,4000,1,4000,10,0,5612010,1185⟩, 39, 150,
      [⟨outer40_41_40, outer40_41_40_ok, 14550⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨40,42,4400,125,3637,1375,125,5375010,1216⟩, 44, 143,
      [⟨outer40_41_40, outer40_41_40_ok, 14350⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨45,42,4800,125,3334,1500,250,5176345,1247⟩, 47, 140,
      [⟨outer40_41_40, outer40_41_40_ok, 15025⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨48,42,4800,162,3334,1944,324,4812750,1202⟩, 50, 136,
      [⟨outer40_41_40, outer40_41_40_ok, 14625⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨51,42,5200,133,3077,1729,399,5010437,1277⟩, 54, 131,
      [⟨outer40_41_40, outer40_41_40_ok, 13875⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨55,42,5600,125,2858,1750,500,5091499,1335⟩, 58, 126,
      [⟨outer40_41_40, outer40_41_40_ok, 13400⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 14125⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨59,42,6000,120,2667,1800,600,5173175,1393⟩, 61, 119,
      [⟨outer40_41_40, outer40_41_40_ok, 13075⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 13375⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 14150⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨62,42,6000,135,2667,2025,675,4844279,1348⟩, 63, 117,
      [⟨outer40_41_40, outer40_41_40_ok, 13075⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 13500⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 14575⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨64,42,6000,145,2667,2175,725,4640760,1320⟩, 65, 118,
      [⟨outer40_41_40, outer40_41_40_ok, 12975⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 13100⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 13375⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 14050⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15525⟩]⟩,
    ⟨⟨66,42,6400,129,2500,2064,774,4930614,1405⟩, 69, 119,
      [⟨outer41_41_39, outer41_41_39_ok, 13450⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 14725⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 15525⟩]⟩,
    ⟨⟨70,42,6800,125,2353,2125,875,5016992,1461⟩, 73, 122,
      [⟨outer41_41_39, outer41_41_39_ok, 13300⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 13950⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 15525⟩]⟩,
    ⟨⟨74,42,6800,139,2353,2363,973,4629063,1403⟩, 78, 124,
      [⟨brief44_43_40, brief44_43_40_ok, 15525⟩]⟩,
    ⟨⟨79,42,7200,137,2223,2466,1096,4629698,1444⟩, 90, 127,
      [⟨lower46_42, lower46_42_ok, 15525⟩]⟩,
    ⟨⟨91,42,8000,140,2000,2800,1400,4481217,1497⟩, 108, 135,
      [⟨high983, high983_ok, 15525⟩]⟩,
    ⟨⟨109,42,9200,142,1740,3266,1846,4327757,1578⟩, 130, 147,
      [⟨high560, high560_ok, 15525⟩]⟩,
    ⟨⟨131,42,10800,141,1482,3807,2397,4330841,1710⟩, 152, 164,
      [⟨high650, high650_ok, 15525⟩]⟩]

private theorem run41x0_ok : Schedule 6400 40 41 0 4 36 run41x0 := by decide +kernel

theorem closed41x0 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 41 6400 40)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False :=
  schedule_sound hp h hs hS run41x0_ok h.hd


private def run41x5 : List Strip :=
   [⟨⟨36,42,4000,1,4000,10,0,5612010,1185⟩, 42, 146,
      [⟨outer40_41_40, outer40_41_40_ok, 17025⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨43,42,4400,193,3637,2123,193,4850671,1155⟩, 47, 140,
      [⟨outer40_41_40, outer40_41_40_ok, 18125⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨48,42,4800,162,3334,1944,324,4812750,1202⟩, 57, 127,
      [⟨outer40_41_40, outer40_41_40_ok, 14975⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 16500⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 21125⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨58,42,5600,143,2858,2002,572,4758694,1291⟩, 65, 114,
      [⟨outer40_41_40, outer40_41_40_ok, 14225⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 14575⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 15425⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 17575⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨66,42,6400,129,2500,2064,774,4930614,1405⟩, 70, 109,
      [⟨outer40_41_40, outer40_41_40_ok, 14200⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 14750⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 16050⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 19225⟩,
      ⟨outer40_41_40, outer40_41_40_ok, 22775⟩]⟩,
    ⟨⟨71,42,6800,128,2353,2176,896,4915985,1446⟩, 77, 112,
      [⟨outer41_41_39, outer41_41_39_ok, 14475⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 15500⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 17925⟩,
      ⟨outer41_41_39, outer41_41_39_ok, 22775⟩]⟩,
    ⟨⟨78,42,7200,134,2223,2412,1072,4719532,1458⟩, 83, 116,
      [⟨brief43_47_40, brief43_47_40_ok, 14800⟩,
      ⟨brief43_47_40, brief43_47_40_ok, 16225⟩,
      ⟨brief43_47_40, brief43_47_40_ok, 19425⟩,
      ⟨brief43_47_40, brief43_47_40_ok, 22775⟩]⟩,
    ⟨⟨84,42,7600,136,2106,2584,1224,4634578,1484⟩, 96, 121,
      [⟨lower46_42, lower46_42_ok, 17725⟩,
      ⟨lower46_42, lower46_42_ok, 22775⟩]⟩,
    ⟨⟨97,42,8400,140,1905,2940,1540,4421942,1524⟩, 116, 130,
      [⟨high994, high994_ok, 19900⟩,
      ⟨high994, high994_ok, 22775⟩]⟩,
    ⟨⟨117,42,9600,146,1667,3504,2044,4164807,1581⟩, 137, 145,
      [⟨high560, high560_ok, 22775⟩]⟩,
    ⟨⟨138,42,11200,143,1429,4004,2574,4253562,1726⟩, 159, 163,
      [⟨high650, high650_ok, 22775⟩]⟩]

private theorem run41x5_ok : Schedule 8800 40 41 5 33 36 run41x5 := by decide +kernel

theorem closed41x5 {p : Parameters} {s i j : ℕ}
    (hp : p.σ=5) (h : Conditions p s i j 41 8800 40)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False :=
  schedule_sound hp h hs hS run41x5_ok h.hd

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.RowsDebit
end
