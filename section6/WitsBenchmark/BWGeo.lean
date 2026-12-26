/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoBell
public import WitsBenchmark.V14GeoSheet
public import WitsBenchmark.V14GeoBoxCode_M

@[expose] public section

/-! Fast exact forms of the box and observation costs, the normal tables and the price strips (families V14GeoRegion, V14GeoObs,
V14GeoSheet, V14GeoBand, V14GeoExtra). The look-up tree and the two proofs `shTree_eq`, `extra_eq` are taken from `BGeo.lean` of the folder b-rapid. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 200000
namespace BW.Geo
open Wits.Gaussian.V14 Wits.Gaussian.V14.Geo Wits.Gaussian.TableBound
open BW
noncomputable section
def Sm (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i v => Nat.add v (f i)) n
theorem serial_eq (f : Nat → Nat) (n : Nat) : serial f n = Sm f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [serial,ih]; rfl
def shTree (k : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (0) (sheet15) (Nat.ble k 15)) (sheet14) (Nat.ble k 14)) (Bool.rec (motive := fun _ => Nat) (sheet13) (sheet12) (Nat.ble k 12)) (Nat.ble k 13)) (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (sheet11) (sheet10) (Nat.ble k 10)) (Bool.rec (motive := fun _ => Nat) (sheet9) (sheet8) (Nat.ble k 8)) (Nat.ble k 9)) (Nat.ble k 11)) (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (sheet7) (sheet6) (Nat.ble k 6)) (Bool.rec (motive := fun _ => Nat) (sheet5) (sheet4) (Nat.ble k 4)) (Nat.ble k 5)) (Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) (sheet3) (sheet2) (Nat.ble k 2)) (Bool.rec (motive := fun _ => Nat) (sheet1) (sheet0) (Nat.ble k 0)) (Nat.ble k 1)) (Nat.ble k 3)) (Nat.ble k 7)
theorem shTree_eq (k : Nat) : pdfSheet k = shTree k := by
  by_cases h : k < 17
  · exact (by decide +kernel : ∀ k : Fin 17, pdfSheet k.val = shTree k.val) ⟨k,h⟩
  · have hn (m : Nat) (hm : m < 16) : Nat.ble k m = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
    obtain ⟨m,rfl⟩ : ∃ m, k = m+16 := ⟨k-16,by omega⟩
    have e : pdfSheet (m+16) = 0 := rfl
    rw [e]
    unfold shTree
    simp only [hn 7 (by omega),hn 11 (by omega),hn 13 (by omega),hn 14 (by omega),hn 15 (by omega)]
def shW (d : Nat) : Nat := raw% shTree (Nat.div d 1000) >>> (100*Nat.mod d 1000)
def upF (d : Nat) : Nat := raw% shW d &&& 1125899906842623
def loF (d : Nat) : Nat := raw% (shW d >>> 50) &&& 1125899906842623
theorem land50 (x : Nat) : x % 1125899906842624 = Nat.land x 1125899906842623 := (Nat.and_two_pow_sub_one_eq_mod x 50).symm
theorem up_eq (d : Nat) : sheetUp d = upF d := by unfold sheetUp sheetPair upF shW; rw [shTree_eq,land50]; rfl
theorem lo_eq (d : Nat) : sheetLo d = loF d := by unfold sheetLo sheetPair loF shW; rw [shTree_eq,land50]; rfl
def shT (d : Nat) : Bool := force (shW d) fun w => both (Nat.beq (raw% (w >>> 50) &&& 1125899906842623) (bL (raw% 50*d))) (Nat.beq (raw% w &&& 1125899906842623) (bU (raw% 50*d)))
theorem shT_ok {d : Nat} (h : shT d = true) : sheetOK d = true := by
  unfold shT at h
  rw [force_eq,both_iff,beq_iff,beq_iff] at h
  unfold sheetOK
  rw [decide_eq_true_iff,lo_eq,up_eq,bL_eq,bU_eq]
  exact h
/-! the boxes -/
/-- 1242 unless the three conditions of `permit` hold -/
def ext (V Y A R C : Nat) : Nat := pick (Nat.ble 1 C) (pick (Nat.ble (raw% A+R) (raw% (V*R)/1000)) (pick (Nat.ble (raw% 400000*(A+R)) (raw% Y*V*R)) 0 1242) 1242) 1242
theorem ext_eq (V Y Q A C U : Nat) : (if permit V Y Q A C then U else U+1242) = Nat.add U (ext V Y A (Nat.mul Q C) C) := by
  unfold ext permit
  simp only [pick_ble,Nat.mul_eq,Nat.add_eq,dv]
  by_cases h₁ : 1 ≤ C
  · by_cases h₂ : A+Q*C ≤ V*(Q*C)/1000
    · by_cases h₃ : 400000*(A+Q*C) ≤ Y*V*(Q*C)
      · rw [decide_eq_true ⟨h₁,h₂,h₃⟩,if_pos rfl,if_pos h₁,if_pos h₂,if_pos h₃,Nat.add_zero]
      · rw [decide_eq_false (fun h => h₃ h.2.2),if_neg Bool.false_ne_true,if_pos h₁,if_pos h₂,if_neg h₃]
    · rw [decide_eq_false (fun h => h₂ h.2.1),if_neg Bool.false_ne_true,if_pos h₁,if_neg h₂]
  · rw [decide_eq_false (fun h => h₁ h.1),if_neg Bool.false_ne_true,if_neg h₁]
theorem mx_eq (a b : Nat) : max a b = Nat.add a (Nat.sub b a) := by show _ = a+(b-a); omega
def boxF (L U Y Q A : Nat) : Nat := inl%
  let y := 20*Y; let z := 20*(Y+1); let l := y-U; let D := upF (l+((L-z)-l)); let h := y-L; let C := loF (h+((U-z)-h));
  (Nat.pow (U+ext L Y A (Q*C) C) 2*A*D)/(4000000*(A+Q*D))+1
theorem box_eq (L U Y Q A : Nat) : boxBill L U Y Q A = boxF L U Y Q A := by
  unfold boxBill boxF
  (try dsimp only)
  rw [ext_eq,lo_eq,up_eq,← Nat.pow_two]
  unfold lowNoise highNoise natUp
  rw [mx_eq,mx_eq]
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq,dv]
def capF (V Y Q A : Nat) : Nat := inl%
  let y := 20*Y; let l := y-V; let w := shW (l+((V-20*(Y+1))-l)); let D := w &&& 1125899906842623; let C := (w >>> 50) &&& 1125899906842623;
  (Nat.pow (V+ext V Y A (Q*C) C) 2*A*D)/(4000000*(A+Q*D))+1
theorem cap_eq (V Y Q A : Nat) : billCap V Y Q A = capF V Y Q A := by
  unfold billCap capF
  (try dsimp only)
  rw [ext_eq,lo_eq,up_eq,← Nat.pow_two]
  unfold noiseAt natUp upF loF
  rw [mx_eq]
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,Nat.pow_eq,dv,sr,ld]
def wdF (w j : Nat) : Nat := raw% (w >>> (128*j)) &&& 340282366920938463463374607431768211455
theorem wd_eq (w j : Nat) : wordAt w j = wdF w j := (Nat.and_two_pow_sub_one_eq_mod (w>>>(128*j)) 128).symm
/-! the packed fee -/
def bnd (n : Nat) : Nat := (pick (Nat.ble n 20) (pick (Nat.ble n 9) (pick (Nat.ble n 4) (pick (Nat.ble n 1) (pick (Nat.ble n 0) band0 band1) (pick (Nat.ble n 2) band2 (pick (Nat.ble n 3) band3 band4))) (pick (Nat.ble n 6) (pick (Nat.ble n 5) band5 band6) (pick (Nat.ble n 7) band7 (pick (Nat.ble n 8) band8 band9)))) (pick (Nat.ble n 14) (pick (Nat.ble n 11) (pick (Nat.ble n 10) band10 band11) (pick (Nat.ble n 12) band12 (pick (Nat.ble n 13) band13 band14))) (pick (Nat.ble n 17) (pick (Nat.ble n 15) band15 (pick (Nat.ble n 16) band16 band17)) (pick (Nat.ble n 18) band18 (pick (Nat.ble n 19) band19 band20))))) (pick (Nat.ble n 31) (pick (Nat.ble n 25) (pick (Nat.ble n 22) (pick (Nat.ble n 21) band21 band22) (pick (Nat.ble n 23) band23 (pick (Nat.ble n 24) band24 band25))) (pick (Nat.ble n 28) (pick (Nat.ble n 26) band26 (pick (Nat.ble n 27) band27 band28)) (pick (Nat.ble n 29) band29 (pick (Nat.ble n 30) band30 band31)))) (pick (Nat.ble n 36) (pick (Nat.ble n 33) (pick (Nat.ble n 32) band32 band33) (pick (Nat.ble n 34) band34 (pick (Nat.ble n 35) band35 band36))) (pick (Nat.ble n 39) (pick (Nat.ble n 37) band37 (pick (Nat.ble n 38) band38 band39)) (pick (Nat.ble n 40) band40 (pick (Nat.ble n 41) band41 band42))))))
theorem bnd_eq : ∀ n : Fin 43, bnd n.val = cutBands n.val := by decide +kernel
def qt (j k : Nat) : Nat := raw% k-(k-(j+1))
def wdt (i j : Nat) : Nat := raw% (qLower40 i+10)-qLower40 j
def pkF (i j : Nat) : Nat := force (raw% 4*(i+1)) fun a => raw% 150000000000000000*oldBand+wdt (a-164) a*band0+Sm (fun k => wdt (a+qt j (4*k)) (a+qt j (4*(k+1)))*bnd (Nat.div (qt j (4*(k+1))) 4)) 42
theorem qt_eq (j k : Nat) : qt j (Nat.mul 4 k) = q40 j k := by unfold qt q40; show 4*k-(4*k-(j+1)) = min (4*k) (j+1); omega
theorem Sm_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = g i) : Sm f n = Sm g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Sm f n + f n = Sm g n + g n
    rw [ih fun i hi => h i (by omega),h n (by omega)]
theorem pkF_eq (i j : Nat) : pkF i j = packedFee oldBand cutBook i j := by
  have h : ∀ k < 42, Nat.mul (wdt (Nat.add (a40 i) (qt j (Nat.mul 4 k))) (Nat.add (a40 i) (qt j (Nat.mul 4 (Nat.add k 1))))) (bnd (Nat.div (qt j (Nat.mul 4 (Nat.add k 1))) 4)) =
      width40 (s40 i j k) (s40 i j (k+1))*cutBook (q40 j (k+1)) := fun k hk => by
    rw [qt_eq,qt_eq]
    have hq : q40 j (k+1)/4 < 43 := by unfold q40; omega
    have hb : bnd (Nat.div (q40 j (k+1)) 4) = cutBands (q40 j (k+1)/4) := bnd_eq ⟨q40 j (k+1)/4,hq⟩
    show width40 (s40 i j k) (s40 i j (k+1))*bnd (Nat.div (q40 j (k+1)) 4) = _
    rw [hb]; rfl
  have h' := Sm_congr h
  have h₀ : cutBook 0 = band0 := rfl
  have h₁ : 150*prec = 150000000000000000 := by decide +kernel
  unfold packedFee
  rw [serial_eq,← h',h₀,h₁]
  unfold pkF
  rw [force_eq]
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
  rfl
def bxC (L U Q W N : Nat) : Nat := raw% Sm (fun n => force (wdF W n) fun A => boxF L U (raw% 150+n) Q A) N+80000*(bU (raw% 50*(L-3000))+bU (raw% 50*(28000-U)))
theorem bxC_eq (L U Q W N : Nat) : bxC L U Q W N = serial (fun n => boxBill L U (sight n) Q (wordAt W n)) N+80000*(bellUpper (50*(L-3000))+bellUpper (50*(28000-U))) := by
  unfold bxC sight
  simp only [serial_eq,box_eq,wd_eq,bU_eq,force_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
theorem code_eq (i j I J : Nat) : boxCode i j I J = serial (fun n => boxBill (signalN i j) (signalN I J) (sight n) (qLower40 (r40 I (widen J))) (wordAt (packedFee oldBand cutBook I (widen J)) n)) 1250+
    80000*(bellUpper (50*(signalN i j-3000))+bellUpper (50*(28000-signalN I J))) := by unfold boxCode; (try dsimp only)
def bxT (i j I J c : Nat) : Bool := force (signalN i j) fun L => force (signalN I J) fun U => force (qLower40 (r40 I (widen J))) fun Q => force (pkF I (widen J)) fun W => Nat.beq (bxC L U Q W 1250) c
theorem bxT_ok {i j I J c : Nat} (h : bxT i j I J c = true) : boxCode i j I J = c := by
  unfold bxT at h
  rw [force_eq,force_eq,force_eq,force_eq,beq_iff,bxC_eq,pkF_eq] at h
  exact (code_eq i j I J).trans h
def obC (V Q W N : Nat) : Nat := raw% Sm (fun n => force (wdF W n) fun A => capF V (raw% 150+n) Q A) N+80000*(bU (raw% 50*(V-3000))+bU (raw% 50*(28000-V)))
theorem obC_eq (V Q W N : Nat) : obC V Q W N = serial (fun n => billCap V (sight n) Q (wordAt W n)) N+80000*(bellUpper (50*(V-3000))+bellUpper (50*(28000-V))) := by
  unfold obC sight
  simp only [serial_eq,cap_eq,wd_eq,bU_eq,force_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_eq]
def obT (i j c : Nat) : Bool := force (signalN i j) fun V => force (qLower40 (r40 i j)) fun Q => force (pkF i j) fun W => Nat.beq (obC V Q W 1250) c
theorem obT_ok {i j c : Nat} (h : obT i j c = true) : obsBill oldBand cutBook i j = c := by
  unfold obT at h
  rw [force_eq,force_eq,force_eq,beq_iff,obC_eq,pkF_eq] at h
  unfold obsBill rangeBill tailBill
  exact h
theorem inspect_of {f g : Nat → Bool} {n : Nat} (hf : ∀ k, g k = true → f k = true) (h : all g 0 n = true) : inspectAll f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h' := (all_iff _ _ _).mp h
    unfold inspectAll
    rw [Bool.and_eq_true]
    have k := h' n (by omega); rw [Nat.zero_add] at k
    exact ⟨hf n k,ih ((all_iff _ _ _).mpr fun k hk => h' k (by omega))⟩
theorem sheet_of {a n : Nat} (h : all (fun x => shT (Nat.add a x)) 0 n = true) : inspectAll (fun x => sheetOK (a+x)) n = true := inspect_of (fun _ hx => shT_ok hx) h
end
end BW.Geo
