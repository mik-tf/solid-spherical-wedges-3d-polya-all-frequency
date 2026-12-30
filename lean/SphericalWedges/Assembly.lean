import SphericalWedges.Basic
import SphericalWedges.AngularCounting
import SphericalWedges.QuarterStep

/-!
Master assembly theorems for `SphericalWedges`:
1. `angular_counting_master`: uniform Dirichlet & Neumann angular bounds for all `a > 0, y >= 0`.
2. `dirichlet_wedge_assembly`: quarter-step midpoint + uniform angular bound assembly.
3. `neumann_wedge_large_z_master`: convex trapezoid + `z >= 6` rational surplus assembly.
4. `neumann_wedge_small_z_master`: `0 < z <= 6` radial trial + angular bound + rational endpoint check.
-/
namespace SphericalWedges
open Lean.Grind

theorem angular_counting_master (a y : Rat) (ha : 0 < a) (hy : 0 ≤ y) :
    (H_D a y : Rat) ≤ (a / 2) * (y * y) ∧
    (a / 2) * (y * y - 1 / 4) ≤ (H_N a y : Rat) :=
  ⟨dirichlet_angular_bound a y ha hy, neumann_angular_bound a y ha hy⟩

theorem dirichlet_wedge_assembly (a I : Rat) (X F cellInt : Nat → Rat) (M : Nat)
    (ha : 0 < a)
    (hX : ∀ j, j < M → 0 ≤ X j)
    (hFX : ∀ j, j < M → F j = X j * X j)
    (hmid : ∀ j, j < M → F j ≤ cellInt j)
    (hint : sumToRat cellInt M ≤ I) :
    sumToRat (fun j => (H_D a (X j) : Rat)) M ≤ (a / 2) * I := by
  have h1 : sumToRat (fun j => (H_D a (X j) : Rat)) M ≤
      sumToRat (fun j => (a / 2) * F j) M := by
    apply sumToRat_le M
    intro j hj
    rw [hFX j hj]
    exact dirichlet_angular_bound a (X j) ha (hX j hj)
  rw [sumToRat_scale] at h1
  have h2 := dirichlet_midpoint_sum_le a I F cellInt M ha hmid hint
  grind

theorem neumann_wedge_large_z_master (a z pi c z13 I int0 : Rat)
    (X F cellInt : Nat → Rat) (M : Nat)
    (ha : 0 < a) (hM : 0 < M) (hz : 6 ≤ z) (hpi3 : 3 < pi) (hpi22 : pi < 22 / 7)
    (hc0 : 0 ≤ c) (hc3 : c * c * c = 9 * pi * pi / 128)
    (hz13_0 : 0 ≤ z13) (hz13_3 : z13 * z13 * z13 = z)
    (hX0_lb : z - c * z13 ≤ X 0)
    (hX_nn : ∀ j, j < M → 0 ≤ X j)
    (hFX : ∀ j, j < M → F j = X j * X j)
    (hFM : F M = 0)
    (h0 : int0 ≤ (z * z + F 0) / 8)
    (hcell : ∀ j, j < M → cellInt j ≤ (F j + F (j + 1)) / 2)
    (hI : I = int0 + sumToRat cellInt M)
    (hJ : (M : Rat) ≤ z / pi + 3 / 4) :
    (a / 2) * I < sumToRat (fun j => (H_N a (X j) : Rat)) M := by
  have hHN : sumToRat (fun j => (a / 2) * (F j - 1 / 4)) M ≤
      sumToRat (fun j => (H_N a (X j) : Rat)) M := by
    apply sumToRat_le M
    intro j hj
    rw [hFX j hj]
    exact neumann_angular_bound a (X j) ha (hX_nn j hj)
  have hsplit : sumToRat (fun j => (a / 2) * (F j - 1 / 4)) M =
      (a / 2) * (sumToRat F M - (M : Rat) / 4) := by
    rw [sumToRat_scale, sumToRat_sub]
    have hones : sumToRat (fun _ => (1 / 4 : Rat)) M = (M : Rat) / 4 := by
      clear hHN hM hX_nn hFX h0 hcell hI hJ hFM hX0_lb
      induction M with
      | zero => simp [sumToRat]; grind
      | succ M ih =>
        simp only [sumToRat] at ih ⊢
        rw [ih]
        push_cast
        grind
    rw [hones]
  have htrap := neumann_trapezoid_sum_ge (z * z) I int0 F cellInt M h0 hcell hFM hI
  have hsurp : (z / pi + 3 / 4) / 4 < (3 * F 0 - z * z) / 8 := by
    rw [hFX 0 hM]
    exact neumann_large_z_surplus z pi c z13 (X 0) hz hpi3 hpi22 hc0 hc3 hz13_0 hz13_3
      (hX_nn 0 hM) hX0_lb
  have hdiff_pos : 0 < (sumToRat F M - (M : Rat) / 4) - I := by
    have : (M : Rat) / 4 ≤ (z / pi + 3 / 4) / 4 := by grind
    grind
  have ha2_pos : 0 < a / 2 := by grind
  have hprod_pos : 0 < (a / 2) * ((sumToRat F M - (M : Rat) / 4) - I) := by
    by_cases hzero : (a / 2) * ((sumToRat F M - (M : Rat) / 4) - I) = 0
    · have : a / 2 = 0 ∨ (sumToRat F M - (M : Rat) / 4) - I = 0 := by grind
      grind
    · have := mul_nonneg (by grind : 0 ≤ a / 2) (by grind : 0 ≤ (sumToRat F M - (M : Rat) / 4) - I)
      grind
  grind

theorem neumann_wedge_small_z_master (a pi z L : Rat)
    (ha : 0 < a) (hpi : 3 < pi) (hz : 0 < z) (hz6 : z ≤ 6) (hL0 : 0 < L)
    (hLz : L * (2 * L + 3) = z * z)
    (hL_mono : ((18 / 5 : Rat) + 1) ^ 2 / ((18 / 5 : Rat) * (2 * (18 / 5) + 3) ^ 3) ≤
      (L + 1) ^ 2 / (L * (2 * L + 3) ^ 3)) :
    (a / 2) * (L * (L + 1)) ≤ (H_N a (L + 1 / 2) : Rat) ∧
    (2 / (9 * pi)) ^ 2 < (L * (L + 1)) ^ 2 / (z ^ 3) ^ 2 := by
  have h1 : (a / 2) * (L * (L + 1)) ≤ (H_N a (L + 1 / 2) : Rat) := by
    have hsq : (L + 1 / 2) * (L + 1 / 2) - 1 / 4 = L * (L + 1) := by grind
    rw [← hsq]
    exact neumann_angular_bound a (L + 1 / 2) ha (by grind)
  have h2 := neumann_small_z_bound pi z L hpi hz hz6 hL0 hL_mono hLz
  exact ⟨h1, h2⟩

end SphericalWedges
