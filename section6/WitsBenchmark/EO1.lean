/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EO
public import WitsBenchmark.EK1

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 200000
/-! Endpoint matrix, part 26: the evaluated blocks (generated). -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
variable {m u : Fin 13 → Fin 48 → ℝ} {UL UR : Fin 13 → ℝ}
theorem blk1 (h : Mot m u UL UR) : Blk2 m u UL UR 2 0 1 kb1 wb1.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb1) (l:=0) (r:=1) (b:=2) (n₀:=0) (g:=1090) (K:=kb1) (by norm_num) (by decide) cdok0p cdok1n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 2 = 545 from by decide +kernel]; exact run_b1) (by decide +kernel)
theorem supb1 (h : Mot m u UL UR) : SupB m u UL UR 2 := sup_of (w:=wb1) (l:=0) (r:=1) (by decide +kernel) (by decide +kernel) (blk1 h).2.2
theorem blk5 (h : Mot m u UL UR) : Blk2 m u UL UR 6 2 3 kb5 wb5.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb5) (l:=2) (r:=3) (b:=6) (n₀:=0) (g:=941) (K:=kb5) (by norm_num) (by decide) cdok2p cdok3n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 6 = 470 from by decide +kernel]; exact run_b5) (by decide +kernel)
theorem supb5 (h : Mot m u UL UR) : SupB m u UL UR 6 := sup_of (w:=wb5) (l:=2) (r:=3) (by decide +kernel) (by decide +kernel) (blk5 h).2.2
theorem blk9 (h : Mot m u UL UR) : Blk2 m u UL UR 10 4 5 kb9 wb9.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb9) (l:=4) (r:=5) (b:=10) (n₀:=0) (g:=843) (K:=kb9) (by norm_num) (by decide) cdok4p cdok5n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 10 = 422 from by decide +kernel]; exact run_b9) (by decide +kernel)
theorem supb9 (h : Mot m u UL UR) : SupB m u UL UR 10 := sup_of (w:=wb9) (l:=4) (r:=5) (by decide +kernel) (by decide +kernel) (blk9 h).2.2
theorem blk13 (h : Mot m u UL UR) : Blk2 m u UL UR 14 6 7 kb13 wb13.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb13) (l:=6) (r:=7) (b:=14) (n₀:=0) (g:=821) (K:=kb13) (by norm_num) (by decide) cdok6p cdok7n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 14 = 410 from by decide +kernel]; exact run_b13) (by decide +kernel)
theorem supb13 (h : Mot m u UL UR) : SupB m u UL UR 14 := sup_of (w:=wb13) (l:=6) (r:=7) (by decide +kernel) (by decide +kernel) (blk13 h).2.2
theorem blk17 (h : Mot m u UL UR) : Blk2 m u UL UR 18 8 9 kb17 wb17.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb17) (l:=8) (r:=9) (b:=18) (n₀:=0) (g:=885) (K:=kb17) (by norm_num) (by decide) cdok8p cdok9n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 18 = 442 from by decide +kernel]; exact run_b17) (by decide +kernel)
theorem supb17 (h : Mot m u UL UR) : SupB m u UL UR 18 := sup_of (w:=wb17) (l:=8) (r:=9) (by decide +kernel) (by decide +kernel) (blk17 h).2.2
theorem blk21 (h : Mot m u UL UR) : Blk2 m u UL UR 22 10 11 kb21 wb21.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb21) (l:=10) (r:=11) (b:=22) (n₀:=0) (g:=1011) (K:=kb21) (by norm_num) (by decide) cdok10p cdok11n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 22 = 506 from by decide +kernel]; exact run_b21) (by decide +kernel)
theorem supb21 (h : Mot m u UL UR) : SupB m u UL UR 22 := sup_of (w:=wb21) (l:=10) (r:=11) (by decide +kernel) (by decide +kernel) (blk21 h).2.2
theorem blk25 (h : Mot m u UL UR) : Blk1 m u UL UR 26 12 (1) kb25 wb25.FM := by
  exact block_grid1 h.env h.hL h.hR (w:=wb25) (l:=12) (b:=26) (n₀:=0) (K:=kb25) (s:=1) (by norm_num) cdok12p (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (.inl ⟨by norm_num,by decide +kernel⟩) (by rw [show ndN 26 = 1101 from by decide +kernel]; exact run_b25) (by decide +kernel)
theorem supb25 (h : Mot m u UL UR) : SupB m u UL UR 26 := sup_of1 (w:=wb25) (l:=12) (by decide +kernel) (by decide +kernel) (blk25 h).2
end Wits.Gaussian.V14.Red.EP
