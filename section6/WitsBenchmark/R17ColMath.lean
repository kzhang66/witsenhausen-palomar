/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17ColEx

@[expose] public section

/-! E.17, force columns: the fast ordinate passes only if the old one passes, and it hands over the same two numbers. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rc
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 400

/-! ### Closed forms of the Hermite numerators -/
theorem herm2 (x q : ℤ) : herm x q 2 = x^2-q := by rw [herm_rec x q 0];simp only [herm];push_cast;ring
theorem herm3 (x q : ℤ) : herm x q 3 = x^3-3*q*x := by
  rw [herm_rec x q 1,herm2,show herm x q 1 = x from rfl];push_cast;ring
theorem herm4 (x q : ℤ) : herm x q 4 = x^4-6*q*x^2+3*q^2 := by rw [herm_rec x q 2,herm3,herm2];push_cast;ring
theorem herm5 (x q : ℤ) : herm x q 5 = x^5-10*q*x^3+15*q^2*x := by rw [herm_rec x q 3,herm4,herm3];push_cast;ring
theorem herm6 (x q : ℤ) : herm x q 6 = x^6-15*q*x^4+45*q^2*x^2-15*q^3 := by
  rw [herm_rec x q 4,herm5,herm4];push_cast;ring
theorem herm7 (x q : ℤ) : herm x q 7 = x^7-21*q*x^5+105*q^2*x^3-105*q^3*x := by
  rw [herm_rec x q 5,herm6,herm5];push_cast;ring

/-! ### Small facts on pairs -/
theorem absP {p n : ℕ} {X : ℤ} (h : (p:ℤ) = X+n) : Nat.add (Nat.sub p n) (Nat.sub n p) = X.natAbs := by
  change (p-n)+(n-p) = _
  omega
theorem fld {p n m c : ℕ} {X : ℤ} (h : (p:ℤ) = X+n) (mc : ℕ) (hm : mc = Nat.mul m c) :
    Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul mc p)) (Nat.mul mc n) = lift ((m:ℤ)*(X*(c:ℤ))) := by
  have e : ((mc*p:ℕ):ℤ) = (m:ℤ)*(X*(c:ℤ))+((mc*n:ℕ):ℤ) := by
    rw [hm];change (((m*c)*p:ℕ):ℤ) = _+(((m*c)*n:ℕ):ℤ)
    push_cast;rw [h];ring
  change (1393796574908163946345982392040522594136121+mc*p)-mc*n = _
  unfold lift BIAS
  generalize (m:ℤ)*(X*(c:ℤ)) = Y at *
  omega
theorem fldP {p n : ℕ} {X : ℤ} (h : (p:ℤ) = X+n) :
    Nat.sub (Nat.add 1393796574908163946345982392040522594136121 (Nat.mul p 1180591620717411303449)) (Nat.mul n 1180591620717411303449) =
    lift (X*(T70:ℤ)) := by
  change (1393796574908163946345982392040522594136121+p*1180591620717411303449)-n*1180591620717411303449 = _
  unfold lift BIAS T70
  omega
/-- A slot is in the range when the value is small. -/
theorem lift_small {c : ℤ} (h : c.natAbs ≤ 1393796574908163946345982392040522594123776) : 1 ≤ lift c ∧ lift c ≤ TOP := by
  unfold lift BIAS TOP
  omega
theorem mul_small {m c W M : ℕ} {X : ℤ} (h : c*X.natAbs ≤ W) (h' : m*W ≤ M) : ((m:ℤ)*(X*(c:ℤ))).natAbs ≤ M := by
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Nat.mul_comm X.natAbs]
  exact (Nat.mul_le_mul_left m h).trans h'

/-- Even and odd powers from the pair of a number. -/
theorem sq_pair {p n t : ℕ} {X : ℤ} (hx : X = (p:ℤ)-n) (h0 : p = 0 ∨ n = 0) (ht : t = Nat.add (Nat.mul p p) (Nat.mul n n)) :
    (t:ℤ) = X^2 ∧ Nat.add p n = X.natAbs := by
  subst ht hx
  constructor
  · change ((p*p+n*n:ℕ):ℤ) = _
    rcases h0 with rfl|rfl <;> push_cast <;> ring
  change p+n = _
  omega

/-- The values 3 to 7 of one side. -/
structure Side (X q : ℤ) (p3 n3 p4 n4 p5 n5 p6 n6 p7 n7 : ℕ) : Prop where
  h3 : (p3:ℤ) = herm X q 3+n3
  h4 : (p4:ℤ) = herm X q 4+n4
  h5 : (p5:ℤ) = herm X q 5+n5
  h6 : (p6:ℤ) = herm X q 6+n6
  h7 : (p7:ℤ) = herm X q 7+n7
theorem side_ok {X : ℤ} {q p n t tt a5p a5n a7p a7n p3 n3 p4 n4 p5 n5 p6 n6 p7 n7 : ℕ} (hx : X = (p:ℤ)-n) (ht : (t:ℤ) = X^2)
    (e₀ : tt = Nat.mul t t)
    (a₁ : a5p = Nat.add tt (15*q*q)) (a₂ : a5n = Nat.mul (10*q) t)
    (a₃ : a7p = Nat.mul t (Nat.add tt (105*q*q))) (a₄ : a7n = Nat.mul (21*q) (Nat.add tt (5*q*q)))
    (e3 : p3 = Nat.add (Nat.mul p t) (Nat.mul n (3*q))) (f3 : n3 = Nat.add (Nat.mul p (3*q)) (Nat.mul n t))
    (e4 : p4 = Nat.add tt (3*q*q)) (f4 : n4 = Nat.mul (6*q) t)
    (e5 : p5 = Nat.add (Nat.mul p a5p) (Nat.mul n a5n)) (f5 : n5 = Nat.add (Nat.mul p a5n) (Nat.mul n a5p))
    (e6 : p6 = Nat.mul t (Nat.add tt (45*q*q))) (f6 : n6 = Nat.mul (15*q) (Nat.add tt (q*q)))
    (e7 : p7 = Nat.add (Nat.mul p a7p) (Nat.mul n a7n)) (f7 : n7 = Nat.add (Nat.mul p a7n) (Nat.mul n a7p)) :
    Side X q p3 n3 p4 n4 p5 n5 p6 n6 p7 n7 := by
  subst e3 f3 e4 f4 e5 f5 e6 f6 e7 f7 a₁ a₂ a₃ a₄ e₀
  simp only [Nat.add_eq,Nat.mul_eq]
  constructor
  · rw [herm3];push_cast;rw [ht,hx];ring
  · rw [herm4];push_cast;rw [ht];ring
  · rw [herm5];push_cast;rw [ht,hx];ring
  · rw [herm6];push_cast;rw [ht];ring
  · rw [herm7];push_cast;rw [ht,hx];ring

theorem bilL {u c p n ap an bp bn x y : ℕ} {κ σ a b : ℤ} (hu : (u:ℤ) = κ+c) (hσ : (p:ℤ) = σ+n) (ha : (ap:ℤ) = a+an) (hb : (bp:ℤ) = b+bn)
    (ex : x = Nat.add (Nat.add (Nat.mul ap u) (Nat.mul an c)) (Nat.add (Nat.mul p bp) (Nat.mul n bn)))
    (ey : y = Nat.add (Nat.add (Nat.mul an u) (Nat.mul ap c)) (Nat.add (Nat.mul p bn) (Nat.mul n bp))) :
    (x:ℤ) = (a*κ+σ*b)+y := by
  subst ex ey
  simp only [Nat.add_eq,Nat.mul_eq]
  push_cast
  rw [hu,hσ,ha,hb]
  ring
theorem bilR {u c p n ap an bp bn x y : ℕ} {κ σ a b : ℤ} (hu : (u:ℤ) = κ+c) (hσ : (p:ℤ) = σ+n) (ha : (ap:ℤ) = a+an) (hb : (bp:ℤ) = b+bn)
    (ex : x = Nat.add (Nat.add (Nat.mul u ap) (Nat.mul c an)) (Nat.add (Nat.mul p bp) (Nat.mul n bn)))
    (ey : y = Nat.add (Nat.add (Nat.mul u an) (Nat.mul c ap)) (Nat.add (Nat.mul p bn) (Nat.mul n bp))) :
    (x:ℤ) = (κ*a+σ*b)+y := by
  subst ex ey
  simp only [Nat.add_eq,Nat.mul_eq]
  push_cast
  rw [hu,hσ,ha,hb]
  ring
theorem sub1 {Pp Pn hp hn x₀ y₀ x y : ℕ} {P h X : ℤ} (hP : (Pp:ℤ) = P+Pn) (hh : (hp:ℤ) = h+hn) (h₀ : (x₀:ℤ) = X+y₀)
    (ex : x = Nat.add x₀ (Nat.add (Nat.mul Pp hn) (Nat.mul Pn hp)))
    (ey : y = Nat.add y₀ (Nat.add (Nat.mul Pp hp) (Nat.mul Pn hn))) : (x:ℤ) = (X-P*h)+y := by
  subst ex ey
  simp only [Nat.add_eq,Nat.mul_eq]
  push_cast
  rw [hP,hh,h₀]
  ring
theorem max_sub (a b : ℕ) : Nat.add a (Nat.sub b a) = max a b := by change a+(b-a) = _;omega

theorem ML0 (R : ℕ) (G Z S : ℤ) : (wL fun i => (hz Z (i+3)).natAbs)*dXz R S+(wL fun i => (hz Z (i+4)).natAbs)*(20*R) = wL (dLz R G Z S 0) := by
  unfold wL dLz;ring
theorem ML1 (R : ℕ) (G Z S : ℤ) : (wL fun i => (hz Z (i+3)).natAbs)*dXz R S+(wL fun i => (hz Z (i+4)).natAbs)*(20*R)+
    (wL fun i => (hz Z (i+2)).natAbs)*dPz R G Z S = wL (dLz R G Z S 1) := by
  unfold wL dLz;ring
theorem MR0 (R : ℕ) (G Z S : ℤ) : (wR fun i => rdN R S (i+3))*(20*(Yz Z).natAbs)+(wR fun i => rdN R S (i+4))*Z.natAbs = wR (dRz R G Z S 0) := by
  unfold wR dRz;ring
theorem MR1 (R : ℕ) (G Z S : ℤ) : (wR fun i => rdN R S (i+3))*(20*(Yz Z).natAbs)+(wR fun i => rdN R S (i+4))*Z.natAbs+
    ((wR fun i => (hs S (i+2)).natAbs+rdN R S (i+2))*dPz R G Z S+(wR fun i => rdN R S (i+2))*(Pz G Z S).natAbs) = wR (dRz R G Z S 1) := by
  unfold wR dRz;ring
theorem wR_add (f g : ℕ → ℕ) : wR f+wR g = wR fun i => f i+g i := by unfold wR;ring

/-- Four small slots from one weighted sum. -/
theorem fourL {W M m : ℕ} {f : ℕ → ℤ} (hW : W = wL fun i => (f i).natAbs) (h : m*(65536*W) ≤ M) :
    ((m:ℤ)*(f 0*((8192000000:ℕ):ℤ))).natAbs ≤ M ∧ ((m:ℤ)*(f 1*((163840000:ℕ):ℤ))).natAbs ≤ M ∧
    ((m:ℤ)*(f 2*((3276800:ℕ):ℤ))).natAbs ≤ M ∧ ((m:ℤ)*(f 3*((65536:ℕ):ℤ))).natAbs ≤ M := by
  unfold wL at hW
  beta_reduce at hW
  refine ⟨mul_small ?_ h,mul_small ?_ h,mul_small ?_ h,mul_small ?_ h⟩ <;> omega
theorem fourR {W M m : ℕ} {f : ℕ → ℤ} (hW : W = wR fun i => (f i).natAbs) (h : m*W ≤ M) :
    ((m:ℤ)*(f 0*((1000000000:ℕ):ℤ))).natAbs ≤ M ∧ ((m:ℤ)*(f 1*((1000000:ℕ):ℤ))).natAbs ≤ M ∧
    ((m:ℤ)*(f 2*((1000:ℕ):ℤ))).natAbs ≤ M ∧ ((m:ℤ)*(f 3*((1:ℕ):ℤ))).natAbs ≤ M := by
  unfold wR at hW
  beta_reduce at hW
  refine ⟨mul_small ?_ h,mul_small ?_ h,mul_small ?_ h,mul_small ?_ h⟩ <;> omega
theorem nat_small {n : ℕ} (h : n*1180591620717411303449 ≤ 1393796574908163946345982392040522594123776) :
    1 ≤ n*T70+BIAS ∧ n*T70+BIAS ≤ TOP := by
  unfold T70 BIAS TOP
  omega
theorem P_small {P : ℤ} (h : P.natAbs*1180591620717411303449 ≤ 1393796574908163946345982392040522594123776) :
    1 ≤ lift (P*(T70:ℤ)) ∧ lift (P*(T70:ℤ)) ≤ TOP := by
  refine lift_small ?_
  rw [Int.natAbs_mul]
  exact h

/-- The packed number of a part from its slots. -/
theorem pack_eq {s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ : ℕ} :
    Nat.add s₅ (Nat.shiftLeft (Nat.add s₁ (Nat.shiftLeft (Nat.add s₂ (Nat.shiftLeft (Nat.add s₃ (Nat.shiftLeft (Nat.add s₄ (Nat.shiftLeft
      (Nat.add 1393796574908163946345982392040522594136121 (Nat.shiftLeft (Nat.add s₆ (Nat.shiftLeft (Nat.add s₇ (Nat.shiftLeft (Nat.add s₈
      (Nat.shiftLeft (Nat.add s₉ (Nat.shiftLeft (Nat.add s₁₀ (Nat.shiftLeft (Nat.add s₁₁ (Nat.shiftLeft (Nat.add s₁₂ (Nat.shiftLeft s₁₃
      288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288)) 288) =
    pkf 288 14 (slotsOf s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃) := by
  rw [pkf_14]
  simp only [slotsOf,Nat.add_eq,shl_eq]
  rfl
theorem range_of {s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃ : ℕ} (h₁ : 1 ≤ s₁ ∧ s₁ ≤ TOP) (h₂ : 1 ≤ s₂ ∧ s₂ ≤ TOP)
    (h₃ : 1 ≤ s₃ ∧ s₃ ≤ TOP) (h₄ : 1 ≤ s₄ ∧ s₄ ≤ TOP) (h₅ : 1 ≤ s₅ ∧ s₅ ≤ TOP) (h₆ : 1 ≤ s₆ ∧ s₆ ≤ TOP) (h₇ : 1 ≤ s₇ ∧ s₇ ≤ TOP)
    (h₈ : 1 ≤ s₈ ∧ s₈ ≤ TOP) (h₉ : 1 ≤ s₉ ∧ s₉ ≤ TOP) (h₁₀ : 1 ≤ s₁₀ ∧ s₁₀ ≤ TOP) (h₁₁ : 1 ≤ s₁₁ ∧ s₁₁ ≤ TOP)
    (h₁₂ : 1 ≤ s₁₂ ∧ s₁₂ ≤ TOP) (h₁₃ : 1 ≤ s₁₃ ∧ s₁₃ ≤ TOP) :
    InRange (slotsOf s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂ s₁₃) := by
  intro i hi
  interval_cases i
  · exact h₅
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact ⟨by unfold slotsOf BIAS;norm_num,by unfold slotsOf BIAS TOP;norm_num⟩
  · exact h₆
  · exact h₇
  · exact h₈
  · exact h₉
  · exact h₁₀
  · exact h₁₁
  · exact h₁₂
  · exact h₁₃

/-- The one test of an ordinate bounds every slot. -/
theorem total_split {mid WL0 WL1 WR0 WR1 p x₁ y₁ v₁ j₁ x₀ y₀ v₀ j₀ : ℕ}
    (h : Nat.add (Nat.mul mid (Nat.add (Nat.mul 65536 (Nat.add WL0 WL1)) (Nat.add WR0 WR1))) (Nat.mul 1180591620717411303449 (Nat.add p
      (Nat.add (Nat.add (Nat.add x₁ y₁) (Nat.add v₁ j₁)) (Nat.add (Nat.add x₀ y₀) (Nat.add v₀ j₀))))) ≤ 1393796574908163946345982392040522594123776) :
    mid*(65536*WL0) ≤ 1393796574908163946345982392040522594123776 ∧ mid*(65536*WL1) ≤ 1393796574908163946345982392040522594123776 ∧
    mid*WR0 ≤ 1393796574908163946345982392040522594123776 ∧ mid*WR1 ≤ 1393796574908163946345982392040522594123776 ∧
    p*1180591620717411303449 ≤ 1393796574908163946345982392040522594123776 ∧
    x₁*1180591620717411303449 ≤ 1393796574908163946345982392040522594123776 ∧ y₁*1180591620717411303449 ≤ 1393796574908163946345982392040522594123776 ∧
    v₁*1180591620717411303449 ≤ 1393796574908163946345982392040522594123776 ∧ j₁*1180591620717411303449 ≤ 1393796574908163946345982392040522594123776 ∧
    x₀*1180591620717411303449 ≤ 1393796574908163946345982392040522594123776 ∧ y₀*1180591620717411303449 ≤ 1393796574908163946345982392040522594123776 ∧
    v₀*1180591620717411303449 ≤ 1393796574908163946345982392040522594123776 ∧ j₀*1180591620717411303449 ≤ 1393796574908163946345982392040522594123776 := by
  have h : mid*(65536*(WL0+WL1)+(WR0+WR1))+1180591620717411303449*(p+((x₁+y₁+(v₁+j₁))+(x₀+y₀+(v₀+j₀)))) ≤
    1393796574908163946345982392040522594123776 := h
  have e : mid*(65536*(WL0+WL1)+(WR0+WR1)) = mid*(65536*WL0)+mid*(65536*WL1)+(mid*WR0+mid*WR1) := by ring
  rw [e] at h
  generalize mid*(65536*WL0) = q₁ at *
  generalize mid*(65536*WL1) = q₂ at *
  generalize mid*WR0 = q₃ at *
  generalize mid*WR1 = q₄ at *
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col.Rc
