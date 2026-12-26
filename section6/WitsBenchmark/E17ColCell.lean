/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColEval_M

@[expose] public section

/-! E.17, force columns: the packed coefficients of one ordinate. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- An odd scale near `2^70`: the kernel hashes numbers by their lowest bits. -/
def T70 : ℕ := 1180591620717411303449
def eP (R : ℕ) (S : ℤ) (x : Bool) : ℕ := cond x (e₁N R S) (e₀N R S)
def bl (x : Bool) : ℕ := cond x 1 0
def br (x : Bool) : ℕ := cond x 0 1

/-- The slots of part `x` (`true`: the weight that carries the mass), with offset. -/
def slotP (R : ℕ) (G Z S : ℤ) (a b : ℕ → ℕ) (x : Bool) : ℕ → ℕ :=
  slotsOf (lift (Pz G Z S*(T70:ℤ)))
    (lift ((midN a b:ℤ)*(Lz G Z S (bl x) 0*8192000000))) (lift ((midN a b:ℤ)*(Lz G Z S (bl x) 1*163840000)))
    (lift ((midN a b:ℤ)*(Lz G Z S (bl x) 2*3276800))) (lift ((midN a b:ℤ)*(Lz G Z S (bl x) 3*65536)))
    (lift ((midN a b:ℤ)*(Rz G Z S (br x) 0*1000000000))) (lift ((midN a b:ℤ)*(Rz G Z S (br x) 1*1000000)))
    (lift ((midN a b:ℤ)*(Rz G Z S (br x) 2*1000))) (lift ((midN a b:ℤ)*(Rz G Z S (br x) 3*1)))
    (dsN R G Z S (eP R S x)*T70+BIAS)
    (ddN a b (thN a b (eP R S x)) (VL G Z S (bl x)) (dL R G Z S a b (bl x))*T70+BIAS)
    (ddN a b (thN a b (eP R S x)) (VR G Z S (br x)) (dR R G Z S a b (br x))*T70+BIAS)
    (ckN R G Z S a b (eP R S x) (thN a b (eP R S x)) (VL G Z S (bl x)) (dL R G Z S a b (bl x))
      (VR G Z S (br x)) (dR R G Z S a b (br x))*T70+BIAS)

def partF (mid rho e p d m : ℕ) (P l₀ l₁ l₂ l₃ r₀ r₁ r₂ r₃ : ℤ) (V D U C : ℕ) (k : ℕ → Bool) : Bool :=
  seqN (Nat.add rho (u0 (Nat.mul e 33740004) 16777216)) fun θ => seqN (Nat.add mid θ) fun μ =>
  packF (liftF (zm P (Int.ofNat T70)))
    (liftF (zm (Int.ofNat mid) (zm l₀ (Int.ofNat 8192000000)))) (liftF (zm (Int.ofNat mid) (zm l₁ (Int.ofNat 163840000))))
    (liftF (zm (Int.ofNat mid) (zm l₂ (Int.ofNat 3276800)))) (liftF (zm (Int.ofNat mid) (zm l₃ (Int.ofNat 65536))))
    (liftF (zm (Int.ofNat mid) (zm r₀ (Int.ofNat 1000000000)))) (liftF (zm (Int.ofNat mid) (zm r₁ (Int.ofNat 1000000))))
    (liftF (zm (Int.ofNat mid) (zm r₂ (Int.ofNat 1000)))) (liftF (zm (Int.ofNat mid) (zm r₃ (Int.ofNat 1))))
    (Nat.add (Nat.mul (u0 (Nat.add (Nat.mul e p) (Nat.mul (Nat.add 16777216 e) d)) 50000000) T70) BIAS)
    (Nat.add (Nat.mul (u0 (Nat.add (Nat.mul θ V) (Nat.mul μ D)) 33554432) T70) BIAS)
    (Nat.add (Nat.mul (u0 (Nat.add (Nat.mul θ U) (Nat.mul μ C)) 33554432) T70) BIAS)
    (Nat.add (Nat.mul (Nat.add (u0 (Nat.mul (Nat.add 16777216 e) m) 50000000)
      (u0 (Nat.mul 102 (Nat.mul μ (Nat.add (Nat.add V D) (Nat.add U C)))) 335544320000)) T70) BIAS) k

def InRange (f : ℕ → ℕ) : Prop := ∀ i < 14, 1 ≤ f i ∧ f i ≤ TOP

theorem partF_ok {R : ℕ} {G Z S : ℤ} {a b : ℕ → ℕ} {x : Bool} {k : ℕ → Bool}
    (h : partF (midN a b) (rhoN a b) (eP R S x) (Pz G Z S).natAbs (dPz R G Z S) (Pm R G Z S) (Pz G Z S)
      (Lz G Z S (bl x) 0) (Lz G Z S (bl x) 1) (Lz G Z S (bl x) 2) (Lz G Z S (bl x) 3)
      (Rz G Z S (br x) 0) (Rz G Z S (br x) 1) (Rz G Z S (br x) 2) (Rz G Z S (br x) 3)
      (VL G Z S (bl x)) (dL R G Z S a b (bl x)) (VR G Z S (br x)) (dR R G Z S a b (br x)) k = true) :
    InRange (slotP R G Z S a b x) ∧ k (pkf 288 14 (slotP R G Z S a b x)) = true := by
  unfold partF at h
  simp only [seqN_eq,liftF_eq,zm_eq,u0_eq] at h
  exact packF_ok h

theorem hs_two (S : ℤ) : hs S 2 = Xz S := by unfold hs Xz;rw [herm_rec S 1000000 0];simp only [herm];push_cast;ring
theorem hz_two (Z : ℤ) : hz Z 2 = Yz Z := by unfold hz Yz;rw [herm_rec Z 2500 0];simp only [herm];push_cast;ring

theorem sideL_eq {α : Type} (R : ℕ) (G Z S : ℤ) (a b : ℕ → ℕ)
    (k : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℕ → ℕ → ℕ → ℕ → α) {e₀ e₁ : ℕ}
    (he₀ : e₀ = epsL R G Z S a 0) (he₁ : e₁ = epsL R G Z S a 1) :
    sideF wLF 15000000000000000000 (Pz G Z S)
      (hz Z 3*hs S 2+20*S*hz Z 4) (hz Z 4*hs S 2+20*S*hz Z 5) (hz Z 5*hs S 2+20*S*hz Z 6) (hz Z 6*hs S 2+20*S*hz Z 7)
      (hz Z 2) (hz Z 3) (hz Z 4) (hz Z 5)
      ((hz Z 3).natAbs*dXz R S+20*R*(hz Z 4).natAbs) ((hz Z 4).natAbs*dXz R S+20*R*(hz Z 5).natAbs)
      ((hz Z 5).natAbs*dXz R S+20*R*(hz Z 6).natAbs) ((hz Z 6).natAbs*dXz R S+20*R*(hz Z 7).natAbs)
      (dPz R G Z S*(hz Z 2).natAbs) (dPz R G Z S*(hz Z 3).natAbs) (dPz R G Z S*(hz Z 4).natAbs)
      (dPz R G Z S*(hz Z 5).natAbs) (e₀+kap R Z S a b) (e₁+kap R Z S a b) k =
    k (Lz G Z S (0:ℕ) 0) (Lz G Z S (0:ℕ) 1) (Lz G Z S (0:ℕ) 2) (Lz G Z S (0:ℕ) 3)
      (Lz G Z S (1:ℕ) 0) (Lz G Z S (1:ℕ) 1) (Lz G Z S (1:ℕ) 2) (Lz G Z S (1:ℕ) 3)
      (VL G Z S 0) (VL G Z S 1) (dL R G Z S a b 0) (dL R G Z S a b 1) := by
  have p : ∀ i, hz Z (i+3)*hs S 2+20*S*hz Z (i+4) = Lz G Z S (0:ℕ) i := fun i => by
    rw [Nat.cast_zero,hs_two];exact Lz_zero G Z S i
  have q : ∀ i, Lz G Z S (0:ℕ) i-Pz G Z S*hz Z (i+2) = Lz G Z S (1:ℕ) i := fun i => by
    rw [Nat.cast_zero,Nat.cast_one];exact Lz_one G Z S i
  have u := dLz_zero R G Z S
  have v := dLz_one R G Z S
  rw [sideF_eq,p 0,p 1,p 2,p 3,q 0,q 1,q 2,q 3,u 0,u 1,u 2,u 3,v 0,v 1,v 2,v 3,
    wLF_eq (fun i => (Lz G Z S (0:ℕ) i).natAbs),wLF_eq (fun i => (Lz G Z S (1:ℕ) i).natAbs),
    wLF_eq (dLz R G Z S 0),wLF_eq (dLz R G Z S 1),he₀,he₁,←Nat.add_assoc,←Nat.add_assoc]
  rfl

theorem sideR_eq {α : Type} (R : ℕ) (G Z S : ℤ) (a b : ℕ → ℕ)
    (k : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℕ → ℕ → ℕ → ℕ → α) {e₀ e₁ : ℕ}
    (he₀ : e₀ = epsR R G Z S b 0) (he₁ : e₁ = epsR R G Z S b 1) :
    sideF wRF 48000000000000000000000000 (Pz G Z S)
      (20*hz Z 2*hs S 3+Z*hs S 4) (20*hz Z 2*hs S 4+Z*hs S 5) (20*hz Z 2*hs S 5+Z*hs S 6) (20*hz Z 2*hs S 6+Z*hs S 7)
      (hs S 2) (hs S 3) (hs S 4) (hs S 5)
      (20*(hz Z 2).natAbs*rdN R S 3+Z.natAbs*rdN R S 4) (20*(hz Z 2).natAbs*rdN R S 4+Z.natAbs*rdN R S 5)
      (20*(hz Z 2).natAbs*rdN R S 5+Z.natAbs*rdN R S 6) (20*(hz Z 2).natAbs*rdN R S 6+Z.natAbs*rdN R S 7)
      (dPz R G Z S*((hs S 2).natAbs+rdN R S 2)+(Pz G Z S).natAbs*rdN R S 2)
      (dPz R G Z S*((hs S 3).natAbs+rdN R S 3)+(Pz G Z S).natAbs*rdN R S 3)
      (dPz R G Z S*((hs S 4).natAbs+rdN R S 4)+(Pz G Z S).natAbs*rdN R S 4)
      (dPz R G Z S*((hs S 5).natAbs+rdN R S 5)+(Pz G Z S).natAbs*rdN R S 5) (e₀+kap R Z S a b) (e₁+kap R Z S a b) k =
    k (Rz G Z S (0:ℕ) 0) (Rz G Z S (0:ℕ) 1) (Rz G Z S (0:ℕ) 2) (Rz G Z S (0:ℕ) 3)
      (Rz G Z S (1:ℕ) 0) (Rz G Z S (1:ℕ) 1) (Rz G Z S (1:ℕ) 2) (Rz G Z S (1:ℕ) 3)
      (VR G Z S 0) (VR G Z S 1) (dR R G Z S a b 0) (dR R G Z S a b 1) := by
  have p : ∀ i, 20*hz Z 2*hs S (i+3)+Z*hs S (i+4) = Rz G Z S (0:ℕ) i := fun i => by
    rw [Nat.cast_zero,hz_two];exact Rz_zero G Z S i
  have q : ∀ i, Rz G Z S (0:ℕ) i-Pz G Z S*hs S (i+2) = Rz G Z S (1:ℕ) i := fun i => by
    rw [Nat.cast_zero,Nat.cast_one];exact Rz_one G Z S i
  have u := dRz_zero R G Z S
  rw [←hz_two] at u
  have v := dRz_one R G Z S
  rw [sideF_eq,p 0,p 1,p 2,p 3,q 0,q 1,q 2,q 3,u 0,u 1,u 2,u 3,v 0,v 1,v 2,v 3,
    wRF_eq (fun i => (Rz G Z S (0:ℕ) i).natAbs),wRF_eq (fun i => (Rz G Z S (1:ℕ) i).natAbs),
    wRF_eq (dRz R G Z S 0),wRF_eq (dRz R G Z S 1),he₀,he₁,←Nat.add_assoc,←Nat.add_assoc]
  rfl

theorem epsL_zero (R : ℕ) (G Z S : ℤ) (a : ℕ → ℕ) :
    cdN (50*(a 1*((hs S 2).natAbs+dXz R S))+50000*(a 2*(S.natAbs+R))) 50000000 = epsL R G Z S a 0 := by
  unfold epsL
  rw [hs_two,zero_mul,add_zero]
theorem epsL_one (R : ℕ) (G Z S : ℤ) (a : ℕ → ℕ) :
    cdN (50*(a 1*((hs S 2).natAbs+dXz R S))+50000*(a 2*(S.natAbs+R))+a 0*Pm R G Z S) 50000000 =
      epsL R G Z S a 1 := by
  unfold epsL
  rw [hs_two,one_mul]
theorem epsR_zero (R : ℕ) (G Z S : ℤ) (b : ℕ → ℕ) :
    cdN (20000*(b 1*(hz Z 2).natAbs)+1000000*(b 2*Z.natAbs)) 50000000 = epsR R G Z S b 0 := by
  unfold epsR
  rw [hz_two,zero_mul,add_zero]
theorem epsR_one (R : ℕ) (G Z S : ℤ) (b : ℕ → ℕ) :
    cdN (20000*(b 1*(hz Z 2).natAbs)+1000000*(b 2*Z.natAbs)+b 0*Pm R G Z S) 50000000 =
      epsR R G Z S b 1 := by
  unfold epsR
  rw [hz_two,one_mul]
theorem chainZ {α : Type} (Z : ℤ) (k : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → α) :
    chain Z (Int.negSucc 2499) (Int.negSucc 4999) (Int.negSucc 7499) (Int.negSucc 9999) (Int.negSucc 12499)
    (Int.negSucc 14999) k = k (hz Z 2) (hz Z 3) (hz Z 4) (hz Z 5) (hz Z 6) (hz Z 7) :=
  chain_eq Z 2500 rfl rfl rfl rfl rfl rfl k
theorem chainS {α : Type} (S : ℤ) (k : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → α) :
    chain S (Int.negSucc 999999) (Int.negSucc 1999999) (Int.negSucc 2999999) (Int.negSucc 3999999)
    (Int.negSucc 4999999) (Int.negSucc 5999999) k =
    k (hs S 2) (hs S 3) (hs S 4) (hs S 5) (hs S 6) (hs S 7) :=
  chain_eq S 1000000 rfl rfl rfl rfl rfl rfl k

def mx (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
theorem mx_eq (a b : ℕ) : mx a b = max a b := by
  unfold mx
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h;exact absurd h (by decide)
    exact (max_eq_left (not_le.mp this).le).symm
  exact (max_eq_right (Nat.le_of_ble_eq_true h)).symm

/-- All coefficients of the ordinate `Z` in the block `G, R` (`S = G-20*Z`). -/
def cellF (R : ℕ) (G Z S : ℤ) (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  chain Z (Int.negSucc 2499) (Int.negSucc 4999) (Int.negSucc 7499) (Int.negSucc 9999) (Int.negSucc 12499)
    (Int.negSucc 14999) fun h₂ h₃ h₄ h₅ h₆ h₇ =>
  chain S (Int.negSucc 999999) (Int.negSucc 1999999) (Int.negSucc 2999999) (Int.negSucc 3999999)
    (Int.negSucc 4999999) (Int.negSucc 5999999) fun k₂ k₃ k₄ k₅ k₆ k₇ =>
  absF Z h₂ h₃ h₄ h₅ h₆ h₇ fun z y A₃ A₄ A₅ A₆ A₇ => absF S k₂ k₃ k₄ k₅ k₆ k₇ fun s x B₃ B₄ B₅ B₆ B₇ =>
  radF R s x B₃ B₄ B₅ B₆ fun r₂ r₃ r₄ r₅ r₆ r₇ => polyF R G Z S z s fun P p d m dx =>
  seqN (Nat.add x r₂) fun c₂ => seqN (Nat.add B₃ r₃) fun c₃ => seqN (Nat.add B₄ r₄) fun c₄ =>
  seqN (Nat.add B₅ r₅) fun c₅ =>
  seqN (kapF A₃ A₄ A₅ A₆ A₇ c₃ c₄ c₅ (Nat.add B₆ r₆) (Nat.add B₇ r₇) a₁ a₂ b₁ b₂) fun κ =>
  seqN (Nat.add (Nat.mul 50 (Nat.mul a₁ (Nat.add x dx))) (Nat.mul 50000 (Nat.mul a₂ (Nat.add s R)))) fun E =>
  seqN (Nat.add (Nat.mul 20000 (Nat.mul b₁ y)) (Nat.mul 1000000 (Nat.mul b₂ z))) fun F =>
  seqZ (zm (Int.ofNat 20) S) fun S' => seqZ (zm (Int.ofNat 20) h₂) fun Y' =>
  seqN (Nat.mul 20 R) fun R' => seqN (Nat.mul 20 y) fun y' =>
  sideF wLF 15000000000000000000 P (za (zm h₃ k₂) (zm S' h₄)) (za (zm h₄ k₂) (zm S' h₅))
    (za (zm h₅ k₂) (zm S' h₆)) (za (zm h₆ k₂) (zm S' h₇)) h₂ h₃ h₄ h₅
    (Nat.add (Nat.mul A₃ dx) (Nat.mul R' A₄)) (Nat.add (Nat.mul A₄ dx) (Nat.mul R' A₅))
    (Nat.add (Nat.mul A₅ dx) (Nat.mul R' A₆)) (Nat.add (Nat.mul A₆ dx) (Nat.mul R' A₇))
    (Nat.mul d y) (Nat.mul d A₃) (Nat.mul d A₄) (Nat.mul d A₅)
    (Nat.add (u0 E 50000000) κ) (Nat.add (u0 (Nat.add E (Nat.mul a₀ m)) 50000000) κ)
    fun l₀ l₁ l₂ l₃ u₀ u₁ u₂ u₃ V₀ V₁ D₀ D₁ =>
  sideF wRF 48000000000000000000000000 P (za (zm Y' k₃) (zm Z k₄)) (za (zm Y' k₄) (zm Z k₅))
    (za (zm Y' k₅) (zm Z k₆)) (za (zm Y' k₆) (zm Z k₇)) k₂ k₃ k₄ k₅
    (Nat.add (Nat.mul y' r₃) (Nat.mul z r₄)) (Nat.add (Nat.mul y' r₄) (Nat.mul z r₅))
    (Nat.add (Nat.mul y' r₅) (Nat.mul z r₆)) (Nat.add (Nat.mul y' r₆) (Nat.mul z r₇))
    (Nat.add (Nat.mul d c₂) (Nat.mul p r₂)) (Nat.add (Nat.mul d c₃) (Nat.mul p r₃))
    (Nat.add (Nat.mul d c₄) (Nat.mul p r₄)) (Nat.add (Nat.mul d c₅) (Nat.mul p r₅))
    (Nat.add (u0 F 50000000) κ) (Nat.add (u0 (Nat.add F (Nat.mul b₀ m)) 50000000) κ)
    fun v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ U₀ U₁ C₀ C₁ =>
  seqN (Nat.div 281474976710656 (mx a₃ b₃)) fun lo => seqN (Nat.add lo 16870002) fun mid =>
  seqN (Nat.sub 16870002 lo) fun rho =>
  seqN (u0 (Nat.mul (Nat.mul (Nat.add 2000000 dx) dx) 16777216) 4000000000000) fun e₁ =>
  seqN (u0 (Nat.mul (Nat.mul (Nat.add 1000000 dx) dx) 16777216) 1000000000000) fun e₀ =>
  partF mid rho e₁ p d m P u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ V₁ D₁ U₀ C₀ fun K₁ =>
  partF mid rho e₀ p d m P l₀ l₁ l₂ l₃ w₀ w₁ w₂ w₃ V₀ D₀ U₁ C₁ fun K₀ => k K₁ K₀

theorem cellF_ok {R : ℕ} {G Z S : ℤ} {a b : ℕ → ℕ} {k : ℕ → ℕ → Bool}
    (h : cellF R G Z S (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) k = true) :
    InRange (slotP R G Z S a b true) ∧ InRange (slotP R G Z S a b false) ∧
    k (pkf 288 14 (slotP R G Z S a b true)) (pkf 288 14 (slotP R G Z S a b false)) = true := by
  unfold cellF at h
  rw [chainZ,chainS,absF_eq,absF_eq,radF_eq,polyF_eq] at h
  simp only [seqN_eq] at h
  rw [kapF_eq] at h
  simp only [seqZ_eq,zm_eq,za_eq,Nat.add_eq,Nat.mul_eq,u0_eq,mx_eq,Int.ofNat_eq_coe,Nat.cast_ofNat] at h
  rw [sideL_eq R G Z S a b _ (epsL_zero R G Z S a) (epsL_one R G Z S a)] at h
  rw [sideR_eq R G Z S a b _ (epsR_zero R G Z S b) (epsR_one R G Z S b)] at h
  obtain ⟨h₁,h⟩ := partF_ok (x:=true) h
  obtain ⟨h₀,h⟩ := partF_ok (x:=false) h
  exact ⟨h₁,h₀,h⟩
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
