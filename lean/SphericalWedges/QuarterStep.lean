import SphericalWedges.Basic

/-!
Quarter-step convex trapezoid / midpoint assembly and algebraic threshold proofs:
1. Finite layer-cake double-sum swap (`layer_cake_sum`).
2. Dirichlet midpoint sum bound (`dirichlet_midpoint_sum_le`).
3. Neumann convex trapezoid surplus identity (`neumann_trapezoid_sum_ge`).
4. Large-`z` (`z >= 6`) rational surplus proof (`neumann_large_z_surplus`) using `3 < pi < 22/7`.
5. Small-`z` (`0 < z <= 6`) radial trial algebraic identity, monotonicity numerator (`< 0`),
   and rational endpoint certificate at `L = 18/5` (`neumann_small_z_bound`).
-/
namespace SphericalWedges
open Lean.Grind

theorem layer_cake_sum (ind : Nat → Nat → Nat) (A B : Nat) :
    sumToNat (fun i => sumToNat (fun j => ind i j) B) A =
    sumToNat (fun j => sumToNat (fun i => ind i j) A) B := by
  induction A with
  | zero =>
    simp only [sumToNat]
    induction B with
    | zero => rfl
    | succ B ihB =>
      simp only [sumToNat]
      omega
  | succ A ihA =>
    simp only [sumToNat]
    rw [ihA]
    have hadd := sumToNat_add (fun j => sumToNat (fun i => ind i j) A) (fun j => ind A j) B
    rw [← hadd]

theorem dirichlet_midpoint_sum_le (a I : Rat) (F cellInt : Nat → Rat) (M : Nat)
    (ha : 0 < a)
    (hmid : ∀ j, j < M → F j ≤ cellInt j)
    (hint : sumToRat cellInt M ≤ I) :
    (a / 2) * sumToRat F M ≤ (a / 2) * I := by
  have hsum : sumToRat F M ≤ sumToRat cellInt M := sumToRat_le M hmid
  have hdiff : 0 ≤ I - sumToRat F M := by grind
  have := mul_nonneg (by grind : 0 ≤ a / 2) hdiff
  grind

theorem neumann_trapezoid_sum_ge (F0 I int0 : Rat) (F cellInt : Nat → Rat) (M : Nat)
    (h0 : int0 ≤ (F0 + F 0) / 8)
    (hcell : ∀ j, j < M → cellInt j ≤ (F j + F (j + 1)) / 2)
    (hzero : F M = 0)
    (hI : I = int0 + sumToRat cellInt M) :
    (3 * F 0 - F0) / 8 ≤ sumToRat F M - I := by
  have htrap : sumToRat cellInt M ≤ sumToRat (fun j => (F j + F (j + 1)) / 2) M :=
    sumToRat_le M hcell
  have hhalf : sumToRat (fun j => (F j + F (j + 1)) / 2) M =
      sumToRat F M - F 0 / 2 + F M / 2 := by
    have hdiff : sumToRat (fun j => (F (j + 1) - F j) / 2) M = (F M - F 0) / 2 := by
      have hscale : sumToRat (fun j => (F (j + 1) - F j) / 2) M =
          (1 / 2 : Rat) * sumToRat (fun j => F (j + 1) - F j) M := by
        rw [← sumToRat_scale]
        apply sumToRat_congr
        intro k _
        grind
      rw [hscale, sumToRat_telescope]
      grind
    have hcombine : sumToRat (fun j => (F j + F (j + 1)) / 2) M =
        sumToRat F M + sumToRat (fun j => (F (j + 1) - F j) / 2) M := by
      rw [← sumToRat_add]
      apply sumToRat_congr
      intro k _
      grind
    rw [hcombine, hdiff]
    grind
  rw [hzero] at hhalf
  grind

theorem c_cube_rational_bound (pi : Rat) (hpi : pi < 22 / 7) (hpi0 : 0 < pi) :
    9 * pi * pi / 128 < (89 / 100 : Rat) * (89 / 100) * (89 / 100) := by
  have hpi_sq : pi * pi < (22 / 7 : Rat) * (22 / 7) := by
    have h1 := mul_nonneg (by grind : 0 ≤ (22 / 7 : Rat) - pi) (by grind : 0 ≤ (22 / 7 : Rat) + pi)
    have hne : pi * pi ≠ (22 / 7 : Rat) * (22 / 7) := by
      intro heq
      have hprod : ((22 / 7 : Rat) - pi) * ((22 / 7 : Rat) + pi) = 0 := by grind
      have : (22 / 7 : Rat) - pi = 0 ∨ (22 / 7 : Rat) + pi = 0 := by grind
      grind
    grind
  have hnum : (9 : Rat) * ((22 / 7 : Rat) * (22 / 7)) / 128 < (89 / 100 : Rat) * (89 / 100) * (89 / 100) := by
    grind
  grind

theorem neumann_large_z_surplus (z pi c z13 Xq : Rat)
    (hz : 6 ≤ z) (hpi3 : 3 < pi) (hpi22 : pi < 22 / 7)
    (hc0 : 0 ≤ c) (hc3 : c * c * c = 9 * pi * pi / 128)
    (hz13_0 : 0 ≤ z13) (hz13_3 : z13 * z13 * z13 = z)
    (_hXq0 : 0 ≤ Xq) (hXq : z - c * z13 ≤ Xq) :
    (z / pi + 3 / 4) / 4 < (3 * (Xq * Xq) - z * z) / 8 := by
  have hc_lt : c < 89 / 100 := by
    apply lt_of_cube_lt_cube hc0 (by grind)
    rw [hc3]
    exact c_cube_rational_bound pi hpi22 (by grind)
  have hz33 : (33 / 10 : Rat) * z13 ≤ z := by
    apply le_of_cube_le_cube (mul_nonneg (by grind) hz13_0) (by grind)
    have hlhs : ((33 / 10 : Rat) * z13) * ((33 / 10 : Rat) * z13) * ((33 / 10 : Rat) * z13) =
        ((33 / 10 : Rat) * (33 / 10) * (33 / 10)) * (z13 * z13 * z13) := by grind
    rw [hlhs, hz13_3]
    have h36 : (33 / 10 : Rat) * (33 / 10) * (33 / 10) ≤ z * z := by
      have hz2 : 36 ≤ z * z := by
        have := mul_nonneg (by grind : 0 ≤ z - 6) (by grind : 0 ≤ z + 6)
        grind
      have hnum : (33 / 10 : Rat) * (33 / 10) * (33 / 10) ≤ 36 := by grind
      grind
    have hdiff := mul_nonneg (by grind : 0 ≤ z * z - (33 / 10 : Rat) * (33 / 10) * (33 / 10)) (by grind : 0 ≤ z)
    grind
  have hcz_le : c * z13 ≤ (89 / 330 : Rat) * z := by
    have h1 : c * z13 ≤ (89 / 100 : Rat) * z13 := by
      have := mul_nonneg (by grind : 0 ≤ (89 / 100 : Rat) - c) hz13_0
      grind
    have h2 : (89 / 100 : Rat) * z13 ≤ (89 / 330 : Rat) * z := by
      have := mul_nonneg (by grind : (0 : Rat) ≤ 89 / 330) (by grind : 0 ≤ z - (33 / 10 : Rat) * z13)
      grind
    grind
  have hXq_lb : (241 / 330 : Rat) * z ≤ Xq := by grind
  have hXq_sq : ((241 / 330 : Rat) * z) * ((241 / 330 : Rat) * z) ≤ Xq * Xq := by
    have := mul_nonneg (by grind : 0 ≤ Xq - (241 / 330 : Rat) * z) (by grind : 0 ≤ Xq + (241 / 330 : Rat) * z)
    grind
  have hsurplus : (3 * (((241 / 330 : Rat) * z) * ((241 / 330 : Rat) * z)) - z * z) / 8 ≤
      (3 * (Xq * Xq) - z * z) / 8 := by grind
  have hpi_inv : z / pi < z / 3 := by
    have hpi_ne : pi ≠ 0 := by grind
    have hmul : (z / 3 - z / pi) * (3 * pi) = z * (pi - 3) := by
      have : z / pi * (3 * pi) = 3 * z := by
        rw [Rat.div_def]
        have hpi_inv_eq : pi⁻¹ * pi = 1 := Rat.inv_mul_cancel pi hpi_ne
        grind
      grind
    have hpos : 0 < z * (pi - 3) := by
      have := mul_nonneg (by grind : 0 ≤ z) (by grind : 0 ≤ pi - 3)
      by_cases heq : z * (pi - 3) = 0
      · have : z = 0 ∨ pi - 3 = 0 := by grind
        grind
      · grind
    have h3pi : 0 < 3 * pi := by grind
    by_cases hle : z / 3 ≤ z / pi
    · have hnonpos : (z / 3 - z / pi) * (3 * pi) ≤ 0 := by
        have := mul_nonneg (by grind : 0 ≤ z / pi - z / 3) (by grind : 0 ≤ 3 * pi)
        grind
      grind
    · grind
  have hquad : (z / 3 + 3 / 4) / 4 <
      (3 * (((241 / 330 : Rat) * z) * ((241 / 330 : Rat) * z)) - z * z) / 8 := by
    have hdiff : (3 * (((241 / 330 : Rat) * z) * ((241 / 330 : Rat) * z)) - z * z) / 8 -
        (z / 3 + 3 / 4) / 4 =
        ((21781 / 290400 : Rat) * (z - 6) * (z - 6) + (59293 / 72600 : Rat) * (z - 6) + 97411 / 48400) := by
      grind
    have hz6 := mul_nonneg (mul_nonneg (by grind : (0 : Rat) ≤ 21781 / 290400) (by grind : 0 ≤ z - 6))
      (by grind : 0 ≤ z - 6)
    have hz6b := mul_nonneg (by grind : (0 : Rat) ≤ 59293 / 72600) (by grind : 0 ≤ z - 6)
    grind
  grind

theorem radial_trial_quotient_identity (l : Rat) (_hl : 0 ≤ l) :
    (l * l + l * (l + 1)) / (2 * l + 1) * (2 * l + 3) = l * (2 * l + 3) := by
  have hpos : 2 * l + 1 ≠ 0 := by grind
  have h1 : (l * l + l * (l + 1)) / (2 * l + 1) = l := by
    rw [Rat.div_def]
    have hinv : (2 * l + 1) * (2 * l + 1)⁻¹ = 1 := Rat.mul_inv_cancel (2 * l + 1) hpos
    grind
  rw [h1]

theorem robin_strict_comparison (QN QR boundaryTerm muN muR : Rat)
    (hb : 0 ≤ boundaryTerm) (hdiff : QN = QR - boundaryTerm)
    (hN : muN ≤ QN) (hR : QR ≤ muR)
    (hstrict : QR = muR → 0 < boundaryTerm) :
    muN < muR := by
  by_cases hqr : QR = muR
  · have hpos := hstrict hqr
    grind
  · grind

theorem small_z_deriv_numerator (L : Rat) :
    2 * L * (2 * L + 3) - (L + 1) * (2 * L + 3) - 6 * L * (L + 1) =
      -(4 * L * L + 5 * L + 3) := by
  grind

theorem small_z_L_lt_18_5 (z L : Rat) (_hz : 0 < z) (hz6 : z ≤ 6) (_hL0 : 0 ≤ L)
    (hL : L * (2 * L + 3) = z * z) : L < 18 / 5 := by
  by_cases hlt : L < 18 / 5
  · exact hlt
  · have hge : 18 / 5 ≤ L := by grind
    have h1 : (18 / 5 : Rat) * (2 * (18 / 5) + 3) ≤ L * (2 * L + 3) := by
      have ha := mul_nonneg (by grind : 0 ≤ L - 18 / 5) (by grind : 0 ≤ 2 * L + 2 * (18 / 5) + 3)
      grind
    have h2 : (36 : Rat) < (18 / 5 : Rat) * (2 * (18 / 5) + 3) := by grind
    have hz2 : z * z ≤ 36 := by
      have := mul_nonneg (by grind : 0 ≤ 6 - z) (by grind : 0 ≤ 6 + z)
      grind
    grind

theorem small_z_endpoint_rat :
    (18 / 5 : Rat) * (2 * (18 / 5) + 3) ^ 3 < ((18 / 5 : Rat) + 1) ^ 2 * (27 / 2) ^ 2 := by
  grind

private theorem rat_div_eq_div {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    a / b = c / d := by
  have hb1 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hb
  have hd1 : d * d⁻¹ = 1 := Rat.mul_inv_cancel d hd
  rw [Rat.div_def, Rat.div_def]
  grind

private theorem rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have hnn : 0 ≤ a * b := mul_nonneg (by grind) (by grind)
  by_cases hzero : a * b = 0
  · have ha1 : a⁻¹ * a = 1 := Rat.inv_mul_cancel a (by grind)
    have : b = 0 := by grind
    grind
  · grind

private theorem small_z_pi_bound (pi : Rat) (hpi : 3 < pi) :
    (2 / (9 * pi)) ^ 2 < (2 / 27 : Rat) ^ 2 := by
  have hpi2 : 9 < pi * pi := by
    have hpos : 0 < (pi - 3) * (pi + 3) := rat_mul_pos (by grind) (by grind)
    grind
  have h9p : (9 * pi) * (9 * pi) ≠ 0 := by
    have hpos : 0 < (9 * pi) * (9 * pi) := rat_mul_pos (by grind) (by grind)
    grind
  have hden_pos : 0 < 729 * (pi * pi) := rat_mul_pos (by grind) (by grind)
  have hmul : ((2 / 27 : Rat) ^ 2 - (2 / (9 * pi)) ^ 2) * (729 * (pi * pi)) = 4 * (pi * pi - 9) := by
    have h9pinv : ((9 * pi) * (9 * pi)) * ((9 * pi) * (9 * pi))⁻¹ = 1 := Rat.mul_inv_cancel _ h9p
    rw [Rat.div_def]
    grind
  by_cases hle : (2 / 27 : Rat) ^ 2 ≤ (2 / (9 * pi)) ^ 2
  · have hnp : ((2 / 27 : Rat) ^ 2 - (2 / (9 * pi)) ^ 2) * (729 * (pi * pi)) ≤ 0 := by
      have := mul_nonneg (by grind : 0 ≤ (2 / (9 * pi)) ^ 2 - (2 / 27 : Rat) ^ 2) (by grind : 0 ≤ 729 * (pi * pi))
      grind
    have : 4 * (pi * pi - 9) ≤ 0 := by grind
    grind
  · grind

private theorem small_z_ratio_rewrite (z L : Rat) (hz : 0 < z) (hL0 : 0 < L)
    (hLz : L * (2 * L + 3) = z * z) :
    (L * (L + 1)) ^ 2 / (z ^ 3) ^ 2 = (L + 1) ^ 2 / (L * (2 * L + 3) ^ 3) := by
  have h2Lpos : 0 < 2 * L + 3 := by grind
  have h2L3pos : 0 < (2 * L + 3) ^ 3 := by
    have hpow : (2 * L + 3) ^ 3 = (2 * L + 3) * (2 * L + 3) * (2 * L + 3) := by grind
    rw [hpow]
    exact rat_mul_pos (rat_mul_pos h2Lpos h2Lpos) h2Lpos
  have hden1 : L * (2 * L + 3) ^ 3 ≠ 0 := by
    have hpos := rat_mul_pos hL0 h2L3pos
    grind
  have hden2 : (z ^ 3) ^ 2 ≠ 0 := by
    have hpow : (z ^ 3) ^ 2 = (z * z) * (z * z) * (z * z) := by grind
    have hzz : 0 < z * z := rat_mul_pos hz hz
    have hpos : 0 < (z ^ 3) ^ 2 := by
      rw [hpow]
      exact rat_mul_pos (rat_mul_pos hzz hzz) hzz
    grind
  apply rat_div_eq_div hden2 hden1
  have hpowL : (L * (L + 1)) ^ 2 = L * L * (L + 1) ^ 2 := by grind
  have hz6 : (z ^ 3) ^ 2 = (z * z) ^ 3 := by grind
  rw [hpowL, hz6, ← hLz]
  grind

theorem neumann_small_z_bound (pi z L : Rat) (hpi : 3 < pi)
    (hz : 0 < z) (_hz6 : z ≤ 6) (hL0 : 0 < L)
    (hL_mono : ((18 / 5 : Rat) + 1) ^ 2 / ((18 / 5 : Rat) * (2 * (18 / 5) + 3) ^ 3) ≤
      (L + 1) ^ 2 / (L * (2 * L + 3) ^ 3))
    (hLz : L * (2 * L + 3) = z * z) :
    (2 / (9 * pi)) ^ 2 < (L * (L + 1)) ^ 2 / (z ^ 3) ^ 2 := by
  have h2_27 := small_z_pi_bound pi hpi
  have heq_rhs := small_z_ratio_rewrite z L hz hL0 hLz
  have hend : (2 / 27 : Rat) ^ 2 < ((18 / 5 : Rat) + 1) ^ 2 / ((18 / 5 : Rat) * (2 * (18 / 5) + 3) ^ 3) := by
    grind
  grind

end SphericalWedges
