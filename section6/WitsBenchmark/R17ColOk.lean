/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17ColMath

@[expose] public section

noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
/-- The fast ordinate: the slots are in the range and the two packed numbers are those of the old evaluator. -/
theorem fast_ok {R G zp zn sp sn CA CB : ℕ} {Z S : ℤ} {κ : ℕ → ℕ → Bool} (hZ : Z = (zp:ℤ)-zn) (hS : S = (sp:ℤ)-sn)
    (z0 : zp = 0 ∨ zn = 0) (s0 : sp = 0 ∨ sn = 0)
    (h : q0 R G zp zn sp sn CA CB (fun ok K₁ K₀ => Bool.rec (motive := fun _ => Bool) false (κ K₁ K₀)
      (Nat.ble ok 1393796574908163946345982392040522594123776)) = true) :
    InRange (slotP R G Z S (f56 CA) (f56 CB) true) ∧ InRange (slotP R G Z S (f56 CA) (f56 CB) false) ∧
    κ (pkf 288 14 (slotP R G Z S (f56 CA) (f56 CB) true)) (pkf 288 14 (slotP R G Z S (f56 CA) (f56 CB) false)) = true := by
  obtain ⟨s,u,e_s,e_u,h⟩ := q0_ex h
  obtain ⟨B2,r2,e_B2,e_r2,h⟩ := q1_ex h
  obtain ⟨k3p,k3n,c2,e_k3p,e_k3n,e_c2,h⟩ := q2_ex h
  obtain ⟨uu,B3,r3,e_uu,e_B3,e_r3,h⟩ := q3_ex h
  obtain ⟨k4p,k4n,c3,e_k4p,e_k4n,e_c3,h⟩ := q4_ex h
  obtain ⟨ke5p,ke5n,B4,r4,e_ke5p,e_ke5n,e_B4,e_r4,h⟩ := q5_ex h
  obtain ⟨k5p,k5n,c4,e_k5p,e_k5n,e_c4,h⟩ := q6_ex h
  obtain ⟨B5,r5,e_B5,e_r5,h⟩ := q7_ex h
  obtain ⟨t,k6p,k6n,c5,q2,e_t,e_k6p,e_k6n,e_c5,e_q2,h⟩ := q8_ex h
  obtain ⟨tt,B6,r6,e_tt,e_B6,e_r6,h⟩ := q9_ex h
  obtain ⟨he5p,he5n,he7p,he7n,ke7p,ke7n,c6,e_he5p,e_he5n,e_he7p,e_he7n,e_ke7p,e_ke7n,e_c6,h⟩ := q10_ex h
  obtain ⟨h3p,h3n,h4p,h4n,h5p,h5n,h6p,h6n,h7p,h7n,k7p,k7n,r7,e_h3p,e_h3n,e_h4p,e_h4n,e_h5p,e_h5n,e_h6p,e_h6n,e_h7p,e_h7n,e_k7p,e_k7n,e_r7,h⟩ := q11_ex h
  obtain ⟨A3,A4,A5,A6,A7,B7,wp,wn,sp2,sn2,t2,q3,q4,a3,b3,e_A3,e_A4,e_A5,e_A6,e_A7,e_B7,e_wp,e_wn,e_sp2,e_sn2,e_t2,e_q3,e_q4,e_a3,e_b3,h⟩ := q12_ex h
  obtain ⟨z,Pp,Pn,ep,en,dx,c7,l0p0,l0n0,g0p0,g0n0,l0p1,l0n1,g0p1,g0n1,l0p2,l0n2,g0p2,g0n2,l0p3,l0n3,g0p3,g0n3,w3,w4,o2,o3,o4,a1,a2,b1,b2,lo,e_z,e_Pp,e_Pn,e_ep,e_en,e_dx,e_c7,e_l0p0,e_l0n0,e_g0p0,e_g0n0,e_l0p1,e_l0n1,e_g0p1,e_g0n1,e_l0p2,e_l0n2,e_g0p2,e_g0n2,e_l0p3,e_l0n3,e_g0p3,e_g0n3,e_w3,e_w4,e_o2,e_o3,e_o4,e_a1,e_a2,e_b1,e_b2,e_lo,h⟩ := q13_ex h
  obtain ⟨A2,p,d,l1p0,l1n0,g1p0,g1n0,l1p1,l1n1,g1p1,g1n1,l1p2,l1n2,g1p2,g1n2,l1p3,l1n3,g1p3,g1n3,z1,z2,s1,s2,EE,ML,rho,e1,e0,e_A2,e_p,e_d,e_l1p0,e_l1n0,e_g1p0,e_g1n0,e_l1p1,e_l1n1,e_g1p1,e_g1n1,e_l1p2,e_l1n2,e_g1p2,e_g1n2,e_l1p3,e_l1n3,e_g1p3,e_g1n3,e_z1,e_z2,e_s1,e_s2,e_EE,e_ML,e_rho,e_e1,e_e0,h⟩ := q14_ex h
  obtain ⟨m,WL0,WL1,WR0,WR1,w2,a0,b0,kap,FF,MR,mid,th1,th0,e_m,e_WL0,e_WL1,e_WR0,e_WR1,e_w2,e_a0,e_b0,e_kap,e_FF,e_MR,e_mid,e_th1,e_th0,h⟩ := q15_ex h
  obtain ⟨VL0,VL1,VR0,VR1,DL0,DL1,DR0,DR1,mu1,mu0,e_VL0,e_VL1,e_VR0,e_VR1,e_DL0,e_DL1,e_DR0,e_DR1,e_mu1,e_mu0,h⟩ := q16_ex h
  obtain ⟨mc0,mc1,mc2,mc3,md0,md1,md2,md3,x1,y1,v1,j1,x0,y0,v0,j0,e_mc0,e_mc1,e_mc2,e_mc3,e_md0,e_md1,e_md2,e_md3,e_x1,e_y1,e_v1,e_j1,e_x0,e_y0,e_v0,e_j0,h⟩ := q17_ex h
  obtain ⟨K1,K0,ok,e_K1,e_K0,e_ok,h⟩ := q18_ex h
  have hPS : (sp:ℤ) = S+sn := by rw [hS];ring
  have hPZ : (zp:ℤ) = Z+zn := by rw [hZ];ring
  obtain ⟨ht,hz'⟩ := sq_pair hZ z0 e_t
  obtain ⟨hu,hs'⟩ := sq_pair hS s0 e_u
  have hz₁ : z = Z.natAbs := e_z.trans hz'
  have hs₁ : s = S.natAbs := e_s.trans hs'
  have t2' : (t:ℤ) = hz Z 2+(2500:ℕ) := by rw [ht,hz_two];unfold Yz;push_cast;ring
  have u2' : (u:ℤ) = hs S 2+(1000000:ℕ) := by rw [hu,hs_two];unfold Xz;push_cast;ring
  obtain ⟨h3,h4,h5,h6,h7⟩ := side_ok (q:=2500) hZ ht e_tt e_he5p e_he5n e_he7p e_he7n e_h3p e_h3n e_h4p e_h4n e_h5p e_h5n e_h6p e_h6n e_h7p e_h7n
  obtain ⟨k3,k4,k5,k6,k7⟩ := side_ok (q:=1000000) hS hu e_uu e_ke5p e_ke5n e_ke7p e_ke7n e_k3p e_k3n e_k4p e_k4n e_k5p e_k5n e_k6p e_k6n e_k7p e_k7n
  have A2' : A2 = (hz Z 2).natAbs := e_A2.trans (absP t2')
  have A3' : A3 = (hz Z 3).natAbs := e_A3.trans (absP h3)
  have A4' : A4 = (hz Z 4).natAbs := e_A4.trans (absP h4)
  have A5' : A5 = (hz Z 5).natAbs := e_A5.trans (absP h5)
  have A6' : A6 = (hz Z 6).natAbs := e_A6.trans (absP h6)
  have A7' : A7 = (hz Z 7).natAbs := e_A7.trans (absP h7)
  have B2' : B2 = (hs S 2).natAbs := e_B2.trans (absP u2')
  have B3' : B3 = (hs S 3).natAbs := e_B3.trans (absP k3)
  have B4' : B4 = (hs S 4).natAbs := e_B4.trans (absP k4)
  have B5' : B5 = (hs S 5).natAbs := e_B5.trans (absP k5)
  have B6' : B6 = (hs S 6).natAbs := e_B6.trans (absP k6)
  have B7' : B7 = (hs S 7).natAbs := e_B7.trans (absP k7)
  -- radii
  have r2' : r2 = rdN R S 2 := by
    have e₁ : rdN R S 1 = R := by simp [rdN,hs,herm]
    rw [e_r2,hs₁,show rdN R S 2 = R*2*((hs S 1).natAbs+rdN R S 1) from rfl,e₁];rfl
  have c2' : c2 = (hs S 2).natAbs+rdN R S 2 := by rw [e_c2,B2',r2'];rfl
  have r3' : r3 = rdN R S 3 := by rw [e_r3,c2'];rfl
  have c3' : c3 = (hs S 3).natAbs+rdN R S 3 := by rw [e_c3,B3',r3'];rfl
  have r4' : r4 = rdN R S 4 := by rw [e_r4,c3'];rfl
  have c4' : c4 = (hs S 4).natAbs+rdN R S 4 := by rw [e_c4,B4',r4'];rfl
  have r5' : r5 = rdN R S 5 := by rw [e_r5,c4'];rfl
  have c5' : c5 = (hs S 5).natAbs+rdN R S 5 := by rw [e_c5,B5',r5'];rfl
  have r6' : r6 = rdN R S 6 := by rw [e_r6,c5'];rfl
  have c6' : c6 = (hs S 6).natAbs+rdN R S 6 := by rw [e_c6,B6',r6'];rfl
  have r7' : r7 = rdN R S 7 := by rw [e_r7,c6'];rfl
  -- the polynomial
  have hP : (Pp:ℤ) = Pz G Z S+Pn := by
    rw [e_Pp,e_Pn,e_wp,e_wn];simp only [Nat.add_eq,Nat.mul_eq];unfold Pz;push_cast;rw [hPS,hPZ];ring
  have p' : p = (Pz G Z S).natAbs := e_p.trans (absP hP)
  have he : (ep:ℤ) = (Z*(S+G)-50000)+en := by
    rw [e_ep,e_en,e_wp,e_wn];simp only [Nat.add_eq,Nat.mul_eq];push_cast;rw [hPS,hPZ];ring
  have d' : d = dPz R G Z S := by
    rw [e_d,absP he,hz₁];unfold dPz;rw [sq];rfl
  have m' : m = Pm R G Z S := by rw [e_m,p',d'];rfl
  have dx' : dx = dXz R S := by rw [e_dx,hs₁];rfl
  have sp2' : (sp2:ℤ) = 20*S+sn2 := by
    rw [e_sp2,e_sn2];simp only [Nat.mul_eq];push_cast;rw [hPS];ring
  have t22 : (t2:ℤ) = 20*hz Z 2+(50000:ℕ) := by
    rw [e_t2];simp only [Nat.mul_eq];push_cast;rw [t2'];push_cast;ring
  -- numerators
  have eL : ∀ i, hz Z (i+3)*hs S 2+20*S*hz Z (i+4) = Lz G Z S (0:ℕ) i := fun i => by
    rw [Nat.cast_zero,hs_two];exact Lz_zero G Z S i
  have eL' : ∀ i, Lz G Z S (0:ℕ) i-Pz G Z S*hz Z (i+2) = Lz G Z S (1:ℕ) i := fun i => by
    rw [Nat.cast_zero,Nat.cast_one];exact Lz_one G Z S i
  have eR : ∀ i, 20*hz Z 2*hs S (i+3)+Z*hs S (i+4) = Rz G Z S (0:ℕ) i := fun i => by
    rw [Nat.cast_zero,hz_two];exact Rz_zero G Z S i
  have eR' : ∀ i, Rz G Z S (0:ℕ) i-Pz G Z S*hs S (i+2) = Rz G Z S (1:ℕ) i := fun i => by
    rw [Nat.cast_zero,Nat.cast_one];exact Rz_one G Z S i
  have L00 : (l0p0:ℤ) = Lz G Z S (0:ℕ) 0+l0n0 := by rw [←eL 0];exact bilL u2' sp2' h3 h4 e_l0p0 e_l0n0
  have L01 : (l0p1:ℤ) = Lz G Z S (0:ℕ) 1+l0n1 := by rw [←eL 1];exact bilL u2' sp2' h4 h5 e_l0p1 e_l0n1
  have L02 : (l0p2:ℤ) = Lz G Z S (0:ℕ) 2+l0n2 := by rw [←eL 2];exact bilL u2' sp2' h5 h6 e_l0p2 e_l0n2
  have L03 : (l0p3:ℤ) = Lz G Z S (0:ℕ) 3+l0n3 := by rw [←eL 3];exact bilL u2' sp2' h6 h7 e_l0p3 e_l0n3
  have L10 : (l1p0:ℤ) = Lz G Z S (1:ℕ) 0+l1n0 := by rw [←eL' 0];exact sub1 hP t2' L00 e_l1p0 e_l1n0
  have L11 : (l1p1:ℤ) = Lz G Z S (1:ℕ) 1+l1n1 := by rw [←eL' 1];exact sub1 hP h3 L01 e_l1p1 e_l1n1
  have L12 : (l1p2:ℤ) = Lz G Z S (1:ℕ) 2+l1n2 := by rw [←eL' 2];exact sub1 hP h4 L02 e_l1p2 e_l1n2
  have L13 : (l1p3:ℤ) = Lz G Z S (1:ℕ) 3+l1n3 := by rw [←eL' 3];exact sub1 hP h5 L03 e_l1p3 e_l1n3
  have R00 : (g0p0:ℤ) = Rz G Z S (0:ℕ) 0+g0n0 := by rw [←eR 0];exact bilR t22 hPZ k3 k4 e_g0p0 e_g0n0
  have R01 : (g0p1:ℤ) = Rz G Z S (0:ℕ) 1+g0n1 := by rw [←eR 1];exact bilR t22 hPZ k4 k5 e_g0p1 e_g0n1
  have R02 : (g0p2:ℤ) = Rz G Z S (0:ℕ) 2+g0n2 := by rw [←eR 2];exact bilR t22 hPZ k5 k6 e_g0p2 e_g0n2
  have R03 : (g0p3:ℤ) = Rz G Z S (0:ℕ) 3+g0n3 := by rw [←eR 3];exact bilR t22 hPZ k6 k7 e_g0p3 e_g0n3
  have R10 : (g1p0:ℤ) = Rz G Z S (1:ℕ) 0+g1n0 := by rw [←eR' 0];exact sub1 hP u2' R00 e_g1p0 e_g1n0
  have R11 : (g1p1:ℤ) = Rz G Z S (1:ℕ) 1+g1n1 := by rw [←eR' 1];exact sub1 hP k3 R01 e_g1p1 e_g1n1
  have R12 : (g1p2:ℤ) = Rz G Z S (1:ℕ) 2+g1n2 := by rw [←eR' 2];exact sub1 hP k4 R02 e_g1p2 e_g1n2
  have R13 : (g1p3:ℤ) = Rz G Z S (1:ℕ) 3+g1n3 := by rw [←eR' 3];exact sub1 hP k5 R03 e_g1p3 e_g1n3
  -- weighted sums
  have WL0' : WL0 = wL fun i => (Lz G Z S (0:ℕ) i).natAbs := by
    rw [e_WL0,absP L00,absP L01,absP L02,absP L03];exact wLF_eq fun i => (Lz G Z S (0:ℕ) i).natAbs
  have WL1' : WL1 = wL fun i => (Lz G Z S (1:ℕ) i).natAbs := by
    rw [e_WL1,absP L10,absP L11,absP L12,absP L13];exact wLF_eq fun i => (Lz G Z S (1:ℕ) i).natAbs
  have WR0' : WR0 = wR fun i => (Rz G Z S (0:ℕ) i).natAbs := by
    rw [e_WR0,absP R00,absP R01,absP R02,absP R03];exact wRF_eq fun i => (Rz G Z S (0:ℕ) i).natAbs
  have WR1' : WR1 = wR fun i => (Rz G Z S (1:ℕ) i).natAbs := by
    rw [e_WR1,absP R10,absP R11,absP R12,absP R13];exact wRF_eq fun i => (Rz G Z S (1:ℕ) i).natAbs
  have w2' : w2 = wL fun i => (hz Z (i+2)).natAbs := by rw [e_w2,A2',A3',A4',A5'];exact wLF_eq fun i => (hz Z (i+2)).natAbs
  have w3' : w3 = wL fun i => (hz Z (i+3)).natAbs := by rw [e_w3,A3',A4',A5',A6'];exact wLF_eq fun i => (hz Z (i+3)).natAbs
  have w4' : w4 = wL fun i => (hz Z (i+4)).natAbs := by rw [e_w4,A4',A5',A6',A7'];exact wLF_eq fun i => (hz Z (i+4)).natAbs
  have q2' : q2 = wR fun i => rdN R S (i+2) := by rw [e_q2,r2',r3',r4',r5'];exact wRF_eq fun i => rdN R S (i+2)
  have q3' : q3 = wR fun i => rdN R S (i+3) := by rw [e_q3,r3',r4',r5',r6'];exact wRF_eq fun i => rdN R S (i+3)
  have q4' : q4 = wR fun i => rdN R S (i+4) := by rw [e_q4,r4',r5',r6',r7'];exact wRF_eq fun i => rdN R S (i+4)
  have o2' : o2 = wR fun i => (hs S (i+2)).natAbs+rdN R S (i+2) := by
    rw [e_o2,B2',B3',B4',B5',q2',←wR_add];exact congrArg (·+_) (wRF_eq fun i => (hs S (i+2)).natAbs)
  have o3' : o3 = wR fun i => (hs S (i+3)).natAbs+rdN R S (i+3) := by
    rw [e_o3,B3',B4',B5',B6',q3',←wR_add];exact congrArg (·+_) (wRF_eq fun i => (hs S (i+3)).natAbs)
  have o4' : o4 = wR fun i => (hs S (i+4)).natAbs+rdN R S (i+4) := by
    rw [e_o4,B4',B5',B6',B7',q4',←wR_add];exact congrArg (·+_) (wRF_eq fun i => (hs S (i+4)).natAbs)
  -- table entries
  have a0' : a0 = f56 CA 0 := e_a0
  have a1' : a1 = f56 CA 1 := e_a1
  have a2' : a2 = f56 CA 2 := e_a2
  have a3' : a3 = f56 CA 3 := e_a3
  have b0' : b0 = f56 CB 0 := e_b0
  have b1' : b1 = f56 CB 1 := e_b1
  have b2' : b2 = f56 CB 2 := e_b2
  have b3' : b3 = f56 CB 3 := e_b3
  have kap' : kap = Col.kap R Z S (f56 CA) (f56 CB) := by
    rw [e_kap,e_z1,e_z2,e_s1,e_s2,w3',w4',o3',o4',a1',a2',b1',b2'];rfl
  have E0' : Nat.succ (Nat.div EE 50000000) = epsL R G Z S (f56 CA) 0 := by
    rw [e_EE,B2',dx',hs₁,a1',a2'];exact epsL_zero R G Z S (f56 CA)
  have E1' : Nat.succ (Nat.div (Nat.add EE (Nat.mul a0 m)) 50000000) = epsL R G Z S (f56 CA) 1 := by
    rw [e_EE,B2',dx',hs₁,a1',a2',a0',m'];exact epsL_one R G Z S (f56 CA)
  have F0' : Nat.succ (Nat.div FF 50000000) = epsR R G Z S (f56 CB) 0 := by
    rw [e_FF,A2',hz₁,b1',b2'];exact epsR_zero R G Z S (f56 CB)
  have F1' : Nat.succ (Nat.div (Nat.add FF (Nat.mul b0 m)) 50000000) = epsR R G Z S (f56 CB) 1 := by
    rw [e_FF,A2',hz₁,b1',b2',b0',m'];exact epsR_one R G Z S (f56 CB)
  have ML' : ML = wL (dLz R G Z S 0) := by rw [e_ML,w3',w4',dx'];exact ML0 R G Z S
  have MLd : Nat.add ML (Nat.mul w2 d) = wL (dLz R G Z S 1) := by
    rw [e_ML,w3',w4',dx',w2',d'];exact ML1 R G Z S
  have MR' : MR = wR (dRz R G Z S 0) := by rw [e_MR,q3',q4',A2',hz₁,hz_two];exact MR0 R G Z S
  have MRd : Nat.add MR (Nat.add (Nat.mul o2 d) (Nat.mul q2 p)) = wR (dRz R G Z S 1) := by
    rw [e_MR,q3',q4',A2',hz₁,hz_two,o2',d',q2',p'];exact MR1 R G Z S
  have VL0' : VL0 = VL G Z S 0 := by rw [e_VL0,WL0'];rfl
  have VL1' : VL1 = VL G Z S 1 := by rw [e_VL1,WL1'];rfl
  have VR0' : VR0 = VR G Z S 0 := by rw [e_VR0,WR0'];rfl
  have VR1' : VR1 = VR G Z S 1 := by rw [e_VR1,WR1'];rfl
  have DL0' : DL0 = dL R G Z S (f56 CA) (f56 CB) 0 := by rw [e_DL0,ML',E0',kap'];exact (Nat.add_assoc _ _ _).symm
  have DL1' : DL1 = dL R G Z S (f56 CA) (f56 CB) 1 := by rw [e_DL1,MLd,E1',kap'];exact (Nat.add_assoc _ _ _).symm
  have DR0' : DR0 = dR R G Z S (f56 CA) (f56 CB) 0 := by rw [e_DR0,MR',F0',kap'];exact (Nat.add_assoc _ _ _).symm
  have DR1' : DR1 = dR R G Z S (f56 CA) (f56 CB) 1 := by rw [e_DR1,MRd,F1',kap'];exact (Nat.add_assoc _ _ _).symm
  have lo' : lo = loN (f56 CA) (f56 CB) := by rw [e_lo,max_sub,a3',b3'];rfl
  have mid' : mid = midN (f56 CA) (f56 CB) := by rw [e_mid,lo'];rfl
  have rho' : rho = rhoN (f56 CA) (f56 CB) := by rw [e_rho,lo'];rfl
  have e1' : e1 = eP R S true := by rw [e_e1,dx'];rfl
  have e0' : e0 = eP R S false := by rw [e_e0,dx'];rfl
  have th1' : th1 = thN (f56 CA) (f56 CB) (eP R S true) := by rw [e_th1,rho',e1'];rfl
  have th0' : th0 = thN (f56 CA) (f56 CB) (eP R S false) := by rw [e_th0,rho',e0'];rfl
  have mu1' : mu1 = midN (f56 CA) (f56 CB)+thN (f56 CA) (f56 CB) (eP R S true) := by rw [e_mu1,mid',th1'];rfl
  have mu0' : mu0 = midN (f56 CA) (f56 CB)+thN (f56 CA) (f56 CB) (eP R S false) := by rw [e_mu0,mid',th0'];rfl
  have x1' : x1 = dsN R G Z S (eP R S true) := by rw [e_x1,e1',p',d'];rfl
  have x0' : x0 = dsN R G Z S (eP R S false) := by rw [e_x0,e0',p',d'];rfl
  have y1' : y1 = ddN (f56 CA) (f56 CB) (thN (f56 CA) (f56 CB) (eP R S true)) (VL G Z S (bl true)) (dL R G Z S (f56 CA) (f56 CB) (bl true)) := by
    rw [e_y1,mu1',th1',VL1',DL1'];rfl
  have y0' : y0 = ddN (f56 CA) (f56 CB) (thN (f56 CA) (f56 CB) (eP R S false)) (VL G Z S (bl false)) (dL R G Z S (f56 CA) (f56 CB) (bl false)) := by
    rw [e_y0,mu0',th0',VL0',DL0'];rfl
  have v1' : v1 = ddN (f56 CA) (f56 CB) (thN (f56 CA) (f56 CB) (eP R S true)) (VR G Z S (br true)) (dR R G Z S (f56 CA) (f56 CB) (br true)) := by
    rw [e_v1,mu1',th1',VR0',DR0'];rfl
  have v0' : v0 = ddN (f56 CA) (f56 CB) (thN (f56 CA) (f56 CB) (eP R S false)) (VR G Z S (br false)) (dR R G Z S (f56 CA) (f56 CB) (br false)) := by
    rw [e_v0,mu0',th0',VR1',DR1'];rfl
  have j1' : j1 = ckN R G Z S (f56 CA) (f56 CB) (eP R S true) (thN (f56 CA) (f56 CB) (eP R S true)) (VL G Z S (bl true))
      (dL R G Z S (f56 CA) (f56 CB) (bl true)) (VR G Z S (br true)) (dR R G Z S (f56 CA) (f56 CB) (br true)) := by
    rw [e_j1,e1',m',mu1',VL1',DL1',VR0',DR0'];rfl
  have j0' : j0 = ckN R G Z S (f56 CA) (f56 CB) (eP R S false) (thN (f56 CA) (f56 CB) (eP R S false)) (VL G Z S (bl false))
      (dL R G Z S (f56 CA) (f56 CB) (bl false)) (VR G Z S (br false)) (dR R G Z S (f56 CA) (f56 CB) (br false)) := by
    rw [e_j0,e0',m',mu0',VL0',DL0',VR1',DR1'];rfl
  -- packed numbers
  have K1' : K1 = pkf 288 14 (slotP R G Z S (f56 CA) (f56 CB) true) := by
    rw [e_K1,fldP hP,fld L10 mc0 e_mc0,fld L11 mc1 e_mc1,fld L12 mc2 e_mc2,fld L13 mc3 e_mc3,
      fld R00 md0 e_md0,fld R01 md1 e_md1,fld R02 md2 e_md2,fld R03 md3 e_md3,x1',y1',v1',j1',mid']
    exact pack_eq
  have K0' : K0 = pkf 288 14 (slotP R G Z S (f56 CA) (f56 CB) false) := by
    rw [e_K0,fldP hP,fld L00 mc0 e_mc0,fld L01 mc1 e_mc1,fld L02 mc2 e_mc2,fld L03 mc3 e_mc3,
      fld R10 md0 e_md0,fld R11 md1 e_md1,fld R12 md2 e_md2,fld R13 md3 e_md3,x0',y0',v0',j0',mid']
    exact pack_eq
  -- the range
  have h : Bool.rec (motive := fun _ => Bool) false (κ K1 K0) (Nat.ble ok 1393796574908163946345982392040522594123776) = true := h
  obtain ⟨hk,h⟩ : Nat.ble ok 1393796574908163946345982392040522594123776 = true ∧ κ K1 K0 = true := by
    revert h
    cases Nat.ble ok 1393796574908163946345982392040522594123776
    · exact fun h => absurd h (by simp)
    exact fun h => ⟨rfl,h⟩
  have hk := Nat.le_of_ble_eq_true hk
  rw [e_ok] at hk
  obtain ⟨m₁,m₂,m₃,m₄,m₅,n₁,n₂,n₃,n₄,n₅,n₆,n₇,n₈⟩ := total_split hk
  rw [mid'] at m₁ m₂ m₃ m₄
  rw [p'] at m₅
  rw [x1'] at n₁
  rw [y1'] at n₂
  rw [v1'] at n₃
  rw [j1'] at n₄
  rw [x0'] at n₅
  rw [y0'] at n₆
  rw [v0'] at n₇
  rw [j0'] at n₈
  obtain ⟨a₁,a₂,a₃,a₄⟩ := fourL WL1' m₂
  obtain ⟨b₁,b₂,b₃,b₄⟩ := fourL WL0' m₁
  obtain ⟨c₁,c₂,c₃,c₄⟩ := fourR WR0' m₃
  obtain ⟨d₁,d₂,d₃,d₄⟩ := fourR WR1' m₄
  refine ⟨range_of (P_small m₅) (lift_small a₁) (lift_small a₂) (lift_small a₃) (lift_small a₄) (lift_small c₁) (lift_small c₂) (lift_small c₃)
      (lift_small c₄) (nat_small n₁) (nat_small n₂) (nat_small n₃) (nat_small n₄),
    range_of (P_small m₅) (lift_small b₁) (lift_small b₂) (lift_small b₃) (lift_small b₄) (lift_small d₁) (lift_small d₂) (lift_small d₃)
      (lift_small d₄) (nat_small n₅) (nat_small n₆) (nat_small n₇) (nat_small n₈),?_⟩
  rw [←K1',←K0']
  exact h

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rc
