/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17BandLo
public import WitsBenchmark.R17LoDat
public import WitsBenchmark.E17RiskTree

@[expose] public section

/-! E.17, risk tables by an analytic mesh: joining rows and bands; shape of the six tables. -/
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option autoImplicit false

theorem rcons {P : ℕ → Prop} {a b : ℕ} (h : P a) (t : ∀ i, Nat.succ a ≤ i → i ≤ b → P i) : ∀ i, a ≤ i → i ≤ b → P i := by
  intro i h₁ h₂
  rcases Nat.lt_or_eq_of_le h₁ with k|rfl
  · exact t i k h₂
  exact h
theorem rnil {P : ℕ → Prop} {a : ℕ} (h : P a) : ∀ i, a ≤ i → i ≤ a → P i := fun i h₁ h₂ => by
  obtain rfl : i = a := Nat.le_antisymm h₂ h₁
  exact h
theorem jnH {t : RT} {c a b d : ℕ} (h : ∀ i, a ≤ i → i < b → CellHi t c i) (k : ∀ i, b ≤ i → i < d → CellHi t c i) : ∀ i, a ≤ i → i < d → CellHi t c i := by
  intro i h₁ h₂
  rcases Nat.lt_or_ge i b with q|q
  · exact h i h₁ q
  exact k i q h₂
theorem jnL {t : RT} {c a b d : ℕ} (h : ∀ i, a < i → i ≤ b → CellLo t c i) (k : ∀ i, b < i → i ≤ d → CellLo t c i) : ∀ i, a < i → i ≤ d → CellLo t c i := by
  intro i h₁ h₂
  rcases Nat.lt_or_ge b i with q|q
  · exact k i q h₂
  exact h i h₁ q
theorem bdH (t : RT) (c : ℕ) (L : ℕ → ℕ → ℕ) (m M N Q kn C₀ C₁ kk ke lq z lo hi a b n : ℕ) (hN : N = z+M+1) (hQ : Q = Nat.add (Nat.mul 16 m) lq) (hk : kn = kz c)
    (hs : sgl t 0 320 = true) (hg : t.good = true) (hL : Lit L) (hT : Tabs m (Dl L)) (hP : pars C₀ C₁ kk ke lq m = true)
    (hG : geo z M lo hi a b = true) (hF : fit Q a b C₀ C₁ kk ke n = true) (hC : covU t lo hi b = true)
    (hR : ∀ i, a ≤ i → i ≤ b → rowUp L t kn C₀ C₁ kk ke lq z N lo hi i = true) : ∀ i, a ≤ i → i < b → CellHi t c i := by
  subst hN hQ hk
  exact band_hi hs hg hL hT hP hG hF hC hR
/-- Domination for all rows of a band. -/
def domA (t : RT) (tp a n : ℕ) : Bool := allB n fun j => domL t tp (Nat.add (Nat.succ a) j)
theorem domA_ok {t : RT} {tp a n b : ℕ} (h : domA t tp a n = true) (hb : b = a+n) : ∀ i, a < i → i ≤ b → domL t tp i = true := by
  intro i h₁ h₂
  have := allB_ok h (i-(a+1)) (by omega)
  rwa [show Nat.add (Nat.succ a) (i-(a+1)) = i by rw [Nat.add_eq];omega] at this
theorem bdL (t : RT) (c : ℕ) (L : ℕ → ℕ → ℕ) (m M N Q kn C₀ C₁ kk ke lq z J G lo tp a b n d ex : ℕ) (hN : N = z+M+1) (hQ : Q = Nat.add (Nat.mul 16 m) lq) (hk : kn = kz c) (hb : b = a+d)
    (h9 : ∀ i, t.at leafLo 320 i = 0) (hs : sgl t 0 320 = true) (hg : t.good = true) (hL : Lit L) (hE : EOK ex) (hT : TabsL m (Dl L)) (hP : pars C₀ C₁ kk ke lq m = true)
    (hG : geo z M lo tp a b = true) (hH : geL C₀ C₁ ke Q z M J a b = true) (hlt : Nat.ble (Nat.succ lo) tp = true)
    (hF : fit Q a b C₀ C₁ kk ke n = true) (hC : covL t lo a = true) (hD : domA t tp a d = true)
    (hR₀ : rowLo L ex t kn C₀ C₁ kk ke lq z N J G lo tp (Nat.succ a) a = true)
    (hR : ∀ i, Nat.succ a ≤ i → i ≤ b → rowLo L ex t kn C₀ C₁ kk ke lq z N J G lo tp i i = true) : ∀ i, a < i → i ≤ b → CellLo t c i := by
  subst hN hQ hk
  exact band_lo h9 hs hg hL hE hT hP hG hH hlt hF hC (domA_ok hD hb) hR₀ hR
/-- No values from a row on. -/
theorem none_lo {t : RT} {c b d : ℕ} (hs : sgl t 0 320 = true) (hg : t.good = true) (h : tw 0 320 (fun _ s m N => Nat.beq (leafLo s m N (Nat.succ b)) 0) t 0 320 = true) :
    ∀ i, b < i → i ≤ d → CellLo t c i := by
  intro i h₁ _ K Φ y r u hK hn
  have z₀ := tw_ok (P:=fun _ x => x = 0) leafLo (Nat.succ b) (lo0 (Nat.succ_pos b)) (fun _ _ _ _ _ _ h => Nat.eq_of_beq_eq_true h) hs h K (Nat.zero_le K) hK (Nat.zero_le K) hK
  have := atLo_anti hg K (show Nat.succ b ≤ i from h₁)
  rw [z₀] at this
  exact absurd (Nat.le_zero.mp this) hn

theorem H0_sgl : sgl H0 0 320 = true := by decide +kernel
theorem H1_sgl : sgl H1 0 320 = true := by decide +kernel
theorem H2_sgl : sgl H2 0 320 = true := by decide +kernel
theorem L0_sgl : sgl L0 0 320 = true := by decide +kernel
theorem L1_sgl : sgl L1 0 320 = true := by decide +kernel
theorem L2_sgl : sgl L2 0 320 = true := by decide +kernel
theorem H0_shp : shp shH H0 0 320 = true := by decide +kernel
theorem H1_shp : shp shH H1 0 320 = true := by decide +kernel
theorem H2_shp : shp shH H2 0 320 = true := by decide +kernel
theorem L0_shp : shp shL L0 0 320 = true := by decide +kernel
theorem L1_shp : shp shL L1 0 320 = true := by decide +kernel
theorem L2_shp : shp shL L2 0 320 = true := by decide +kernel
theorem L0_top : ∀ i, L0.at leafLo 320 i = 0 := fun _ => rfl
theorem L1_top : ∀ i, L1.at leafLo 320 i = 0 := fun _ => rfl
theorem L2_top : ∀ i, L2.at leafLo 320 i = 0 := fun _ => rfl
end Wits.Gaussian.V14.R17
end
