/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17Sig

@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 4: tables of the monomials on the grid `t = m/10`
in units of `2^-44`; between two nodes the chord of the table is a bound. -/
open Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option maxRecDepth 4000
set_option exponentiation.threshold 2000
variable {t u : ℝ} {i j n T : ℕ}

theorem enc_ok (hT : EOK T) (hn : n < 1001) :
    Enc (pLo T n) (pHi T (n+1)) (Nat.sub S64 (pLo T n)) (Nat.sub S64 (pHi T (n+1))) ((n:ℝ)/10) ((n+1:ℕ)/10) := by
  have a₁ := pLo_ok hT (show n < 1002 by omega)
  have a₂ := pHi_ok hT (show n+1 < 1002 by omega)
  have b₁ (t : ℝ) (ht : t ∈ Icc ((n:ℝ)/10) ((n+1:ℕ)/10)) : (pLo T n:ℝ) ≤ sig t*2^64 :=
    a₁.trans (mul_le_mul_of_nonneg_right (sig_mono ht.1) (by positivity))
  have b₂ (t : ℝ) (ht : t ∈ Icc ((n:ℝ)/10) ((n+1:ℕ)/10)) : sig t*2^64 ≤ pHi T (n+1) :=
    (mul_le_mul_of_nonneg_right (sig_mono ht.2) (by positivity)).trans a₂
  refine ⟨b₁,b₂,fun t ht => ?_,fun t ht => ?_⟩
  · have := sub_real S64 (pLo T n)
    rw [S64_eq] at this
    linarith only [this,b₁ t ht]
  have k := b₂ t ht
  rcases le_total S64 (pHi T (n+1)) with h|h
  · rw [show Nat.sub S64 (pHi T (n+1)) = 0 from Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact mul_nonneg (sig_co t).le (by positivity)
  rw [show ((Nat.sub S64 (pHi T (n+1)):ℕ):ℝ) = S64-pHi T (n+1) from Nat.cast_sub h,S64_eq]
  linarith only [k]

def K928 : ℕ := 272225893536750770770699685945414569164800
theorem K928_eq : (K928:ℝ) = 800*2^128 := by unfold K928;norm_num

/-! ### Upper tables -/
/-- `mono (node)+C/800 ≤ D*2^-44`. -/
def nodeUp (i j P Q C D : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mul K928 (pw i j P Q)) C) (Nat.shiftLeft (Nat.mul 800 D) (Nat.add (Nat.mul 64 (Nat.add i j)) 84))
theorem nodeUp_ok {P Q C D : ℕ} (h : nodeUp i j P Q C D = true) (hp : sig t*2^64 ≤ P) (hq : (1-sig t)*2^64 ≤ Q) :
    mono i j t+(C:ℝ)/(2^64)^(i+j+2)/800 ≤ D/2^44 := by
  have h := le_of_ble h
  have h : ((Nat.add (Nat.mul K928 (pw i j P Q)) C:ℕ):ℝ) ≤ _ := Nat.cast_le.mpr h
  rw [shl_eq,Nat.add_eq,Nat.mul_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,K928_eq,Nat.add_eq,Nat.mul_eq,Nat.add_eq] at h
  have k := pw_hi (i:=i) (j:=j) hp hq
  have e : (2:ℝ)^(64*(i+j)+84) = (2^64)^(i+j)*2^84 := by rw [pow_add,pow_mul]
  rw [e] at h
  have s : (0:ℝ) < (2^64)^(i+j) := by positivity
  rw [pow_add]
  generalize ((2:ℝ)^64)^(i+j) = S at *
  rw [div_div,le_div_iff₀ (by positivity),add_mul]
  have : (C:ℝ)/(S*(2^64)^2*800)*2^44 = C/S/2^84/800 := by field_simp;(try ring)
  rw [this]
  have k' : mono i j t ≤ (pw i j P Q:ℝ)/S := (le_div_iff₀ s).mpr k
  have h' : 800*2^128*((pw i j P Q:ℝ)/S)+C/S ≤ 800*D*2^84 := by
    rw [←mul_div_assoc,←add_div,div_le_iff₀ s]
    push_cast at h
    linarith only [h]
  have h'' : (C:ℝ)/S/2^84/800 = (C:ℝ)/S/(2^84*800) := by rw [div_div]
  rw [h'']
  have : (C:ℝ)/S/(2^84*800)*(2^84*800) = C/S := by field_simp;(try ring)
  linarith only [this,h',k']

/-- Test of one cell `[n/10,(n+1)/10]`; the enclosures are passed as arguments. -/
def cellUp (i j D₀ D₁ P₀ P₁ Q₀ Q₁ : ℕ) : Bool := force (cUp i j P₀ P₁ Q₀ Q₁) fun C =>
  also (nodeUp i j (Nat.add P₀ 2) Q₀ C D₀) (nodeUp i j P₁ (Nat.add Q₁ 2) C D₁)
def testUp (T i j n D₀ D₁ : ℕ) : Bool := force (pLo T n) fun p => force (pHi T (Nat.succ n)) fun q =>
  cellUp i j D₀ D₁ p q (Nat.sub S64 p) (Nat.sub S64 q)

/-- The two enclosures of one node differ by at most two units. -/
theorem gap_ok (hT : EOK T) (hn : n < 1002) : pHi T n ≤ pLo T n+2 := by
  unfold pHi pLo
  have h := (hT n hn).1
  have h' := (hT n hn).2
  set A := Nat.add S100 (Nat.sub (atE T n) 1048576) with hA
  set B := Nat.add S100 (atE T n) with hB
  have a₀ : S100 ≤ A := Nat.le_add_right _ _
  have ab : B ≤ A+1048576 := by
    have : atE T n ≤ Nat.sub (atE T n) 1048576+1048576 := Nat.sub_le_iff_le_add.mp le_rfl
    rw [hA,hB,Nat.add_eq,Nat.add_eq];omega
  have a₁ : 0 < A := lt_of_lt_of_le S_pos a₀
  have b₁ : 0 < B := S100_pos _
  change (V164/A).succ ≤ V164/B+2
  have e : V164/A ≤ V164/B+1 := by
    have h₁ : V164/A*A ≤ V164 := Nat.div_mul_le_self _ _
    have h₂ : V164 < V164/B*B+B := Nat.lt_div_mul_add b₁
    have h₃ : V164/A ≤ S64 := by
      apply Nat.div_le_of_le_mul
      have : V164 = S100*S64 := by unfold V164 S100 S64;norm_num
      rw [this]
      exact Nat.mul_le_mul_right _ a₀
    by_contra hc
    have hc : V164/B+2 ≤ V164/A := by omega
    have h₄ : V164/A*B ≤ V164/A*A+S64*1048576 := by
      calc V164/A*B ≤ V164/A*(A+1048576) := Nat.mul_le_mul_left _ ab
        _ = V164/A*A+V164/A*1048576 := by ring
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ h₃) _
    have h₅ : (V164/B+2)*B ≤ V164/A*B := Nat.mul_le_mul_right _ hc
    have h₆ : S64*1048576 ≤ S100 := by unfold S64 S100;norm_num
    have h₇ : S100 ≤ B := Nat.le_add_right _ _
    have : (V164/B+2)*B = V164/B*B+B+B := by ring
    omega
  exact Nat.succ_le_succ e

theorem node_lo (hT : EOK T) (hn : n < 1002) : sig ((n:ℝ)/10)*2^64 ≤ (Nat.add (pLo T n) 2:ℕ) :=
  (pHi_ok hT hn).trans (by exact_mod_cast gap_ok hT hn)
theorem node_hi (hT : EOK T) (hn : n < 1002) : (1-sig ((n:ℝ)/10))*2^64 ≤ (Nat.add (Nat.sub S64 (pHi T n)) 2:ℕ) := by
  have h₁ := pLo_ok hT hn
  have h₂ : ((pHi T n:ℕ):ℝ) ≤ pLo T n+2 := by exact_mod_cast gap_ok hT hn
  have h₃ := sub_real S64 (pHi T n)
  rw [S64_eq] at h₃
  rw [Nat.add_eq,Nat.cast_add]
  push_cast
  linarith only [h₁,h₂,h₃]

theorem tenth (n : ℕ) (u : ℝ) : ((n:ℝ)+u)/10 = (n:ℝ)/10+u*(1/10) := by ring
theorem tenth' (n : ℕ) : ((n+1:ℕ):ℝ)/10 = (n:ℝ)/10+1/10 := by push_cast;ring

/-- One cell to the right of the origin, for both orders of the exponents. -/
theorem testUp_ok {D₀ D₁ : ℕ} (hT : EOK T) (hn : n < 1001) (h : testUp T i j n D₀ D₁ = true) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) :
    mono i j (((n:ℝ)+u)/10) ≤ (1-u)*(D₀/2^44)+u*(D₁/2^44) := by
  rw [testUp,force_eq,force_eq,cellUp,force_eq] at h
  obtain ⟨h₁,h₂⟩ := also_true h
  have E := enc_ok hT hn
  have k₁ := nodeUp_ok h₁ (node_lo hT (by omega)) (E.q₀ _ (left_mem_Icc.mpr (by rw [tenth'];linarith)))
  have k₂ := nodeUp_ok h₂ (pHi_ok hT (show n+1 < 1002 by omega)) (node_hi hT (show n+1 < 1002 by omega))
  have hc := chord_up (h:=1/10) (by norm_num) (mono_deriv i j) (mono_deriv2 i j)
    (fun x hx => by rw [←tenth'] at hx;have := cUp_ok (i:=i) (j:=j) E hx;rwa [neg_div] at this) u₀ u₁
  rw [←tenth,←tenth'] at hc
  refine hc.trans ?_
  have c₀ : (0:ℝ) ≤ (cUp i j (pLo T n) (pHi T (n+1)) (Nat.sub S64 (pLo T n)) (Nat.sub S64 (pHi T (n+1))):ℝ)/(2^64)^(i+j+2) := by positivity
  change mono i j _+((cUp i j (pLo T n) (pHi T (n+1)) (Nat.sub S64 (pLo T n)) (Nat.sub S64 (pHi T (n+1))):ℕ):ℝ)/_/800 ≤ _ at k₁
  change mono i j _+((cUp i j (pLo T n) (pHi T (n+1)) (Nat.sub S64 (pLo T n)) (Nat.sub S64 (pHi T (n+1))):ℕ):ℝ)/_/800 ≤ _ at k₂
  generalize ((cUp i j (pLo T n) (pHi T (n+1)) (Nat.sub S64 (pLo T n)) (Nat.sub S64 (pHi T (n+1))):ℕ):ℝ)/(2^64)^(i+j+2) = C at *
  have m₁ := mul_le_mul_of_nonneg_left k₁ (sub_nonneg.mpr u₁)
  have m₂ := mul_le_mul_of_nonneg_left k₂ u₀
  have m₃ := mul_le_mul_of_nonneg_left (quarter u) c₀
  linarith only [m₁,m₂,m₃]

/-! ### Lower tables, for sums of monomials -/
def psum (M : ℕ) (a b : ℕ → ℕ) (t : ℝ) : ℝ := ∑ k ∈ range M, mono (a k) (b k) t

/-- `D*2^-44+∑ C/800 ≤ ∑ mono (node)`, all in units `2^(-64 E)`. -/
def nodeDn (E M : ℕ) (a b : ℕ → ℕ) (P Q D P₀ P₁ Q₀ Q₁ : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun x y => Nat.ble y x)
    (fun k f x y => f (Nat.add x (Nat.shiftLeft (Nat.mul K928 (pw (a k) (b k) P Q)) (Nat.sub E (Nat.mul 64 (Nat.add (a k) (b k))))))
      (Nat.add y (Nat.shiftLeft (cDn (a k) (b k) P₀ P₁ Q₀ Q₁) (Nat.sub E (Nat.mul 64 (Nat.add (a k) (b k)))))))
    M 0 (Nat.shiftLeft (Nat.mul 800 D) (Nat.add E 84))

theorem nodeDn_ok {E M : ℕ} {a b : ℕ → ℕ} {P Q D P₀ P₁ Q₀ Q₁ : ℕ} (hE : ∀ k < M, 64*(a k+b k) ≤ E)
    (h : nodeDn E M a b P Q D P₀ P₁ Q₀ Q₁ = true) (hp : (P:ℝ) ≤ sig t*2^64) (hq : (Q:ℝ) ≤ (1-sig t)*2^64) :
    (D:ℝ)/2^44+(∑ k ∈ range M, (cDn (a k) (b k) P₀ P₁ Q₀ Q₁:ℝ)/(2^64)^(a k+b k+2))/800 ≤ psum M a b t := by
  have key : ∀ (M x y : ℕ), (∀ k < M, 64*(a k+b k) ≤ E) → Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun x y => Nat.ble y x)
    (fun k f x y => f (Nat.add x (Nat.shiftLeft (Nat.mul K928 (pw (a k) (b k) P Q)) (Nat.sub E (Nat.mul 64 (Nat.add (a k) (b k))))))
      (Nat.add y (Nat.shiftLeft (cDn (a k) (b k) P₀ P₁ Q₀ Q₁) (Nat.sub E (Nat.mul 64 (Nat.add (a k) (b k)))))))
    M x y = true → (y:ℝ)+2^(E+128)*∑ k ∈ range M, (cDn (a k) (b k) P₀ P₁ Q₀ Q₁:ℝ)/(2^64)^(a k+b k+2) ≤
      x+800*2^(E+128)*psum M a b t := by
    intro M
    induction M with
    | zero => intro x y _ h;have : (y:ℝ) ≤ x := by exact_mod_cast le_of_ble h
              simpa [psum] using this
    | succ k ih =>
      intro x y hE h
      have h' := ih _ _ (fun l hl => hE l (by omega)) h
      have e := hE k (by omega)
      have s : (2:ℝ)^E = 2^(E-64*(a k+b k))*(2^64)^(a k+b k) := by rw [←pow_mul,←pow_add];congr 1;omega
      rw [psum] at h' ⊢
      rw [sum_range_succ,sum_range_succ]
      simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.cast_add,shl_eq,Nat.cast_mul,K928_eq] at h'
      have m := pw_lo (i:=a k) (j:=b k) hp hq
      have p : (0:ℝ) < 2^(E-64*(a k+b k)) := by positivity
      have m' := mul_le_mul_of_nonneg_left m p.le
      have c : (2:ℝ)^(E+128)*((cDn (a k) (b k) P₀ P₁ Q₀ Q₁:ℝ)/(2^64)^(a k+b k+2)) = cDn (a k) (b k) P₀ P₁ Q₀ Q₁*2^(E-64*(a k+b k)) := by
        rw [pow_add,s,pow_add _ (a k+b k)]
        field_simp
        (try ring)
      have d : 800*(2:ℝ)^(E+128)*mono (a k) (b k) t = 800*2^128*(2^(E-64*(a k+b k))*(mono (a k) (b k) t*(2^64)^(a k+b k))) := by
        rw [pow_add,s];ring
      rw [mul_add,mul_add,c,d]
      have m'' := mul_le_mul_of_nonneg_left m' (show (0:ℝ) ≤ 800*2^128 by positivity)
      clear c d s m m' p
      generalize mono (a k) (b k) t*(2^64)^(a k+b k) = β at *
      generalize (2:ℝ)^(E-64*(a k+b k)) = α at *
      generalize (2:ℝ)^(E+128)*∑ k ∈ range k, (cDn (a k) (b k) P₀ P₁ Q₀ Q₁:ℝ)/(2^64)^(a k+b k+2) = γ at *
      generalize 800*(2:ℝ)^(E+128)*∑ k ∈ range k, mono (a k) (b k) t = δ at *
      linarith only [h',m'']
  have h := key M _ _ hE h
  rw [shl_eq,Nat.mul_eq,Nat.cast_mul,Nat.cast_zero,Nat.add_eq] at h
  have p : (0:ℝ) < 800*2^(E+128) := by positivity
  refine le_of_mul_le_mul_left ?_ p
  have e₁ : (2:ℝ)^(E+84) = 2^E*2^84 := pow_add _ _ _
  have e₂ : (2:ℝ)^(E+128) = 2^E*2^128 := pow_add _ _ _
  have e₃ : 800*((2:ℝ)^E*2^128)*((D:ℝ)/2^44) = 800*D*(2^E*2^84) := by ring
  rw [e₁] at h
  rw [e₂] at h ⊢
  rw [mul_add,e₃]
  push_cast at h
  linarith only [h]

def testDn (T E M : ℕ) (a b : ℕ → ℕ) (n D₀ D₁ : ℕ) : Bool := force (pLo T n) fun p => force (pHi T (Nat.succ n)) fun q =>
  also (nodeDn E M a b p (Nat.sub (Nat.sub S64 p) 2) D₀ p q (Nat.sub S64 p) (Nat.sub S64 q))
    (nodeDn E M a b (Nat.sub q 2) (Nat.sub S64 q) D₁ p q (Nat.sub S64 p) (Nat.sub S64 q))

theorem cut_two (x : ℕ) {z : ℝ} (h₀ : 0 ≤ z) (h : (x:ℝ)-2 ≤ z) : ((Nat.sub x 2:ℕ):ℝ) ≤ z := by
  rcases le_total x 2 with k|k
  · rw [show Nat.sub x 2 = 0 from Nat.sub_eq_zero_of_le k,Nat.cast_zero];exact h₀
  rw [show ((Nat.sub x 2:ℕ):ℝ) = x-(2:ℕ) from Nat.cast_sub k]
  push_cast;exact h

theorem psum_deriv (M : ℕ) (a b : ℕ → ℕ) (t : ℝ) : HasDerivAt (psum M a b) (∑ k ∈ range M, mono (a k) (b k) t*slope (a k) (b k) t) t := by
  unfold psum;exact HasDerivAt.fun_sum fun k _ => mono_deriv _ _ _
theorem psum_deriv2 (M : ℕ) (a b : ℕ → ℕ) (t : ℝ) : HasDerivAt (fun t => ∑ k ∈ range M, mono (a k) (b k) t*slope (a k) (b k) t)
    (∑ k ∈ range M, mono (a k) (b k) t*(slope (a k) (b k) t^2-((a k:ℝ)+b k)*(sig t*(1-sig t)))) t :=
  HasDerivAt.fun_sum fun k _ => mono_deriv2 _ _ _

theorem testDn_ok {E M : ℕ} {a b : ℕ → ℕ} {D₀ D₁ : ℕ} (hT : EOK T) (hE : ∀ k < M, 64*(a k+b k) ≤ E) (hn : n < 1001)
    (h : testDn T E M a b n D₀ D₁ = true) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) :
    (1-u)*(D₀/2^44)+u*(D₁/2^44) ≤ psum M a b (((n:ℝ)+u)/10) := by
  rw [testDn,force_eq,force_eq] at h
  obtain ⟨h₁,h₂⟩ := also_true h
  have K := enc_ok hT hn
  have a₁ := pHi_ok hT (show n < 1002 by omega)
  have a₂ : ((pHi T n:ℕ):ℝ) ≤ pLo T n+2 := by exact_mod_cast gap_ok hT (show n < 1002 by omega)
  have b₁ := pLo_ok hT (show n+1 < 1002 by omega)
  have b₂ : ((pHi T (n+1):ℕ):ℝ) ≤ pLo T (n+1)+2 := by exact_mod_cast gap_ok hT (show n+1 < 1002 by omega)
  have ho : (0:ℝ) ≤ 1/10 := by norm_num
  have k₁ := nodeDn_ok hE h₁ (pLo_ok hT (show n < 1002 by omega)) (cut_two _ (mul_nonneg (sig_co _).le (by positivity)) (by
    have hp : pLo T n ≤ S64 := by
      have := (pLo_ok hT (show n < 1002 by omega)).trans (mul_le_of_le_one_left (by positivity) (sig_lt _).le)
      rw [←S64_eq] at this;exact_mod_cast this
    rw [show ((Nat.sub S64 (pLo T n):ℕ):ℝ) = S64-pLo T n from Nat.cast_sub hp,S64_eq]
    linarith only [a₁,a₂]))
  have k₂ := nodeDn_ok hE h₂ (cut_two _ (mul_nonneg (sig_pos _).le (by positivity)) (by linarith only [b₁,b₂]))
    (K.q₁ _ (right_mem_Icc.mpr (by rw [tenth'];linarith)))
  have hc := chord_dn (h:=1/10) (by norm_num) (psum_deriv M a b) (psum_deriv2 M a b)
    (fun x hx => by rw [←tenth'] at hx;exact sum_le_sum fun k _ => cDn_ok (i:=a k) (j:=b k) K hx) u₀ u₁
  rw [←tenth,←tenth'] at hc
  refine le_trans ?_ hc
  have c₀ : (0:ℝ) ≤ ∑ k ∈ range M, (cDn (a k) (b k) (pLo T n) (pHi T (n+1)) (Nat.sub S64 (pLo T n)) (Nat.sub S64 (pHi T (n+1))):ℝ)/(2^64)^(a k+b k+2) :=
    sum_nonneg fun _ _ => by positivity
  generalize ∑ k ∈ range M, (cDn (a k) (b k) (pLo T n) (pHi T (n+1)) (Nat.sub S64 (pLo T n)) (Nat.sub S64 (pHi T (n+1))):ℝ)/(2^64)^(a k+b k+2) = C at *
  have m₁ := mul_le_mul_of_nonneg_left k₁ (sub_nonneg.mpr u₁)
  have m₂ := mul_le_mul_of_nonneg_left k₂ u₀
  have m₃ := mul_le_mul_of_nonneg_left (quarter u) c₀
  linarith only [m₁,m₂,m₃]

/-! ### Whole tables: index `m` stands for `t = (m-1000)/10` -/
def UpTab (i j : ℕ) (D : ℕ → ℕ) : Prop := ∀ m : ℕ, m < 1700 → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
  mono i j (((m:ℝ)-1000+u)/10) ≤ (1-u)*(D m/2^44)+u*(D (m+1)/2^44)
def LoTab (M : ℕ) (a b : ℕ → ℕ) (D : ℕ → ℕ) : Prop := ∀ m : ℕ, m < 1700 → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
  (1-u)*(D m/2^44)+u*(D (m+1)/2^44) ≤ psum M a b (((m:ℝ)-1000+u)/10)

theorem psum_neg (M : ℕ) (a b : ℕ → ℕ) (t : ℝ) : psum M a b (-t) = psum M b a t :=
  sum_congr rfl fun _ _ => mono_neg _ _ _

theorem flip_at {m : ℕ} (h : m < 1000) (u : ℝ) : ((m:ℝ)-1000+u)/10 = -(((999-m:ℕ):ℝ)+(1-u))/10 := by
  rw [Nat.cast_sub (by omega)];push_cast;ring

theorem upTab_ok {D : ℕ → ℕ} (hT : EOK T) (h₁ : ∀ n < 700, testUp T i j n (D (1000+n)) (D (1001+n)) = true)
    (h₂ : ∀ n < 1000, testUp T j i n (D (1000-n)) (D (999-n)) = true) : UpTab i j D := by
  intro m hm u u₀ u₁
  rcases Nat.lt_or_ge m 1000 with h|h
  · have k := testUp_ok hT (by omega) (h₂ (999-m) (by omega)) (sub_nonneg.mpr u₁) (by linarith only [u₀])
    rw [flip_at h u,neg_div,mono_neg]
    rw [show 1000-(999-m) = m+1 by omega,show 999-(999-m) = m by omega] at k
    linarith only [k]
  have k := testUp_ok hT (by omega) (h₁ (m-1000) (by omega)) u₀ u₁
  rw [show 1000+(m-1000) = m by omega,show 1001+(m-1000) = m+1 by omega,Nat.cast_sub h] at k
  push_cast at k
  exact k
theorem loTab_ok {E M : ℕ} {a b : ℕ → ℕ} {D : ℕ → ℕ} (hT : EOK T) (hE : ∀ k < M, 64*(a k+b k) ≤ E)
    (h₁ : ∀ n < 700, testDn T E M a b n (D (1000+n)) (D (1001+n)) = true)
    (h₂ : ∀ n < 1000, testDn T E M b a n (D (1000-n)) (D (999-n)) = true) : LoTab M a b D := by
  intro m hm u u₀ u₁
  rcases Nat.lt_or_ge m 1000 with h|h
  · have k := testDn_ok hT (fun k hk => by rw [add_comm];exact hE k hk) (by omega) (h₂ (999-m) (by omega)) (sub_nonneg.mpr u₁) (by linarith only [u₀])
    rw [flip_at h u,neg_div,psum_neg]
    rw [show 1000-(999-m) = m+1 by omega,show 999-(999-m) = m by omega] at k
    linarith only [k]
  have k := testDn_ok hT hE (by omega) (h₁ (m-1000) (by omega)) u₀ u₁
  rw [show 1000+(m-1000) = m by omega,show 1001+(m-1000) = m+1 by omega,Nat.cast_sub h] at k
  push_cast at k
  exact k

end Wits.Gaussian.V14.R17
end
