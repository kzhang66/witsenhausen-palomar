/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EO
public import WitsBenchmark.EK3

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
theorem blk3 (h : Mot m u UL UR) : Blk2 m u UL UR 4 1 2 kb3 wb3.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb3) (l:=1) (r:=2) (b:=4) (n₀:=0) (g:=1011) (K:=kb3) (by norm_num) (by decide) cdok1p cdok2n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 4 = 506 from by decide +kernel]; exact run_b3) (by decide +kernel)
theorem supb3 (h : Mot m u UL UR) : SupB m u UL UR 4 := sup_of (w:=wb3) (l:=1) (r:=2) (by decide +kernel) (by decide +kernel) (blk3 h).2.2
theorem blk7 (h : Mot m u UL UR) : Blk2 m u UL UR 8 3 4 kb7 wb7.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb7) (l:=3) (r:=4) (b:=8) (n₀:=0) (g:=885) (K:=kb7) (by norm_num) (by decide) cdok3p cdok4n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 8 = 442 from by decide +kernel]; exact run_b7) (by decide +kernel)
theorem supb7 (h : Mot m u UL UR) : SupB m u UL UR 8 := sup_of (w:=wb7) (l:=3) (r:=4) (by decide +kernel) (by decide +kernel) (blk7 h).2.2
theorem blk11 (h : Mot m u UL UR) : Blk2 m u UL UR 12 5 6 kb11 wb11.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb11) (l:=5) (r:=6) (b:=12) (n₀:=0) (g:=821) (K:=kb11) (by norm_num) (by decide) cdok5p cdok6n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 12 = 410 from by decide +kernel]; exact run_b11) (by decide +kernel)
theorem supb11 (h : Mot m u UL UR) : SupB m u UL UR 12 := sup_of (w:=wb11) (l:=5) (r:=6) (by decide +kernel) (by decide +kernel) (blk11 h).2.2
theorem blk15 (h : Mot m u UL UR) : Blk2 m u UL UR 16 7 8 kb15 wb15.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb15) (l:=7) (r:=8) (b:=16) (n₀:=0) (g:=843) (K:=kb15) (by norm_num) (by decide) cdok7p cdok8n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 16 = 422 from by decide +kernel]; exact run_b15) (by decide +kernel)
theorem supb15 (h : Mot m u UL UR) : SupB m u UL UR 16 := sup_of (w:=wb15) (l:=7) (r:=8) (by decide +kernel) (by decide +kernel) (blk15 h).2.2
theorem blk19 (h : Mot m u UL UR) : Blk2 m u UL UR 20 9 10 kb19 wb19.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb19) (l:=9) (r:=10) (b:=20) (n₀:=0) (g:=941) (K:=kb19) (by norm_num) (by decide) cdok9p cdok10n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 20 = 470 from by decide +kernel]; exact run_b19) (by decide +kernel)
theorem supb19 (h : Mot m u UL UR) : SupB m u UL UR 20 := sup_of (w:=wb19) (l:=9) (r:=10) (by decide +kernel) (by decide +kernel) (blk19 h).2.2
theorem blk23 (h : Mot m u UL UR) : Blk2 m u UL UR 24 11 12 kb23 wb23.FM := by
  exact block_grid h.env h.hL h.hR (w:=wb23) (l:=11) (r:=12) (b:=24) (n₀:=0) (g:=1090) (K:=kb23) (by norm_num) (by decide) cdok11p cdok12n (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    (by rw [show ndN 24 = 545 from by decide +kernel]; exact run_b23) (by decide +kernel)
theorem supb23 (h : Mot m u UL UR) : SupB m u UL UR 24 := sup_of (w:=wb23) (l:=11) (r:=12) (by decide +kernel) (by decide +kernel) (blk23 h).2.2
end Wits.Gaussian.V14.Red.EP
