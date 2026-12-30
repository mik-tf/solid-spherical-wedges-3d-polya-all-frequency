import SphericalWedges.Basic

/-!
Uniform discrete angular counting bounds for 3D solid spherical wedges:
For any opening parameter `a = alpha / pi > 0` and any cutoff `y >= 0`,
let `H_D a y` count pairs `(k, n)` with `k >= 1, n >= 0` and `k / a + n + 1 / 2 <= y`,
and `H_N a y` count pairs `(k, n)` with `k >= 0, n >= 0` and `k / a + n + 1 / 2 <= y`.
Then for all `a > 0` and `y >= 0`:
  `(H_D a y : Rat) <= (a / 2) * y * y`
  `(a / 2) * (y * y - 1 / 4) <= (H_N a y : Rat)`
retaining the exact factor `a` down to `a -> 0+`.
-/
namespace SphericalWedges
open Lean.Grind

def H_D (a y : Rat) : Nat :=
  if y < 1 / 2 then 0
  else
    let L := y - 1 / 2
    let p := (ratFloor L).toNat
    sumToNat (fun n => (ratFloor (a * (L - (n : Rat)))).toNat) (p + 1)

def H_N (a y : Rat) : Nat :=
  if y < 1 / 2 then 0
  else
    let L := y - 1 / 2
    let p := (ratFloor L).toNat
    H_D a y + p + 1

theorem sumToRat_nat_id (m : Nat) :
    sumToRat (fun n => (n : Rat)) (m + 1) = (m : Rat) * ((m : Rat) + 1) / 2 := by
  induction m with
  | zero => simp [sumToRat]; grind
  | succ m ih =>
    simp only [sumToRat] at ih ⊢
    rw [ih]
    push_cast
    grind

theorem sum_linear_wedge (L : Rat) (p : Nat) :
    sumToRat (fun n => L - (n : Rat)) (p + 1) =
      ((p : Rat) + 1) * ((p : Rat) + 2 * (L - (p : Rat))) / 2 := by
  rw [sumToRat_sub]
  have hc : sumToRat (fun _ => L) (p + 1) = ((p : Rat) + 1) * L := by
    induction p with
    | zero => simp [sumToRat]; grind
    | succ p ih =>
      simp only [sumToRat] at ih ⊢
      rw [ih]
      push_cast
      grind
  rw [hc, sumToRat_nat_id]
  grind

theorem wedge_square_identity (p t : Rat) :
    (p + 1) * (p + 2 * t) =
      (p + t + 1 / 2) * (p + t + 1 / 2) - (t - 1 / 2) * (t - 1 / 2) := by
  grind

theorem t_minus_half_sq_le (t : Rat) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (t - 1 / 2) * (t - 1 / 2) ≤ 1 / 4 := by
  have hprod : 0 ≤ (1 / 2 - (t - 1 / 2)) * (1 / 2 + (t - 1 / 2)) :=
    mul_nonneg (by grind) (by grind)
  grind

private theorem toNat_cast_of_nonneg {k : Int} (hk : 0 ≤ k) : ((k.toNat : Nat) : Rat) = (k : Rat) := by
  have : (k.toNat : Int) = k := Int.toNat_of_nonneg hk
  exact_mod_cast this

theorem dirichlet_angular_bound (a y : Rat) (ha : 0 < a) (_hy : 0 ≤ y) :
    (H_D a y : Rat) ≤ (a / 2) * (y * y) := by
  by_cases hlt : y < 1 / 2
  · have hHD0 : H_D a y = 0 := by simp [H_D, hlt]
    rw [hHD0]
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0]
    exact mul_nonneg (by grind) (sq_nonneg y)
  · have hge : 1 / 2 ≤ y := by grind
    let L : Rat := y - 1 / 2
    have hL : 0 ≤ L := by grind
    have hfl_nn : 0 ≤ ratFloor L := ratFloor_nonneg hL
    let p : Nat := (ratFloor L).toNat
    have hp_cast : (p : Rat) = (ratFloor L : Rat) := toNat_cast_of_nonneg hfl_nn
    have hHD : H_D a y = sumToNat (fun n => (ratFloor (a * (L - (n : Rat)))).toNat) (p + 1) := by
      dsimp [H_D]
      have hnot : ¬(y < 1 / 2) := hlt
      simp [hnot, L, p]
    rw [hHD, sumToNat_cast]
    have hterm : ∀ n, n < p + 1 →
        ((ratFloor (a * (L - (n : Rat)))).toNat : Rat) ≤ a * (L - (n : Rat)) := by
      intro n hn
      have hnp : (n : Rat) ≤ (p : Rat) := by
        have : n ≤ p := by omega
        exact_mod_cast this
      have hLn : 0 ≤ L - (n : Rat) := by
        have hflL := ratFloor_le L
        grind
      have haLn : 0 ≤ a * (L - (n : Rat)) := mul_nonneg (by grind) hLn
      have hfl_a : 0 ≤ ratFloor (a * (L - (n : Rat))) := ratFloor_nonneg haLn
      rw [toNat_cast_of_nonneg hfl_a]
      exact ratFloor_le _
    have hsum_le : sumToRat (fun n => ((ratFloor (a * (L - (n : Rat)))).toNat : Rat)) (p + 1) ≤
        sumToRat (fun n => a * (L - (n : Rat))) (p + 1) := sumToRat_le (p + 1) hterm
    rw [sumToRat_scale, sum_linear_wedge] at hsum_le
    let t : Rat := L - (p : Rat)
    have hsq := wedge_square_identity (p : Rat) t
    have hy_eq : y = (p : Rat) + t + 1 / 2 := by grind
    have hsq_nn : 0 ≤ (t - 1 / 2) * (t - 1 / 2) := sq_nonneg _
    have hfinal : a * (((p : Rat) + 1) * ((p : Rat) + 2 * t) / 2) ≤ (a / 2) * (y * y) := by
      have hsub : ((p : Rat) + 1) * ((p : Rat) + 2 * t) ≤ y * y := by
        rw [hsq, ← hy_eq]
        grind
      have := mul_nonneg (by grind : 0 ≤ a / 2) (by grind : 0 ≤ y * y - ((p : Rat) + 1) * ((p : Rat) + 2 * t))
      grind
    grind

theorem neumann_angular_bound (a y : Rat) (ha : 0 < a) (_hy : 0 ≤ y) :
    (a / 2) * (y * y - 1 / 4) ≤ (H_N a y : Rat) := by
  by_cases hlt : y < 1 / 2
  · have hHN0 : H_N a y = 0 := by simp [H_N, hlt]
    rw [hHN0]
    have h0 : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0]
    have hprod : 0 ≤ (1 / 2 - y) * (1 / 2 + y) := mul_nonneg (by grind) (by grind)
    have hneg : y * y - 1 / 4 ≤ 0 := by grind
    have hle : 0 ≤ (a / 2) * (1 / 4 - y * y) := mul_nonneg (by grind) (by grind)
    grind
  · have hge : 1 / 2 ≤ y := by grind
    let L : Rat := y - 1 / 2
    have hL : 0 ≤ L := by grind
    have hfl_nn : 0 ≤ ratFloor L := ratFloor_nonneg hL
    let p : Nat := (ratFloor L).toNat
    have hp_cast : (p : Rat) = (ratFloor L : Rat) := toNat_cast_of_nonneg hfl_nn
    have hHN : H_N a y = sumToNat (fun n => (ratFloor (a * (L - (n : Rat)))).toNat + 1) (p + 1) := by
      have h1 : H_N a y = H_D a y + p + 1 := by
        dsimp [H_N]
        have hnot : ¬(y < 1 / 2) := hlt
        simp [hnot, L, p]
      have h2 : H_D a y = sumToNat (fun n => (ratFloor (a * (L - (n : Rat)))).toNat) (p + 1) := by
        dsimp [H_D]
        have hnot : ¬(y < 1 / 2) := hlt
        simp [hnot, L, p]
      have h3 : ∀ m : Nat, sumToNat (fun _ => 1) m = m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => simp only [sumToNat]; omega
      rw [h1, h2]
      have hsum := sumToNat_add (fun n => (ratFloor (a * (L - (n : Rat)))).toNat) (fun _ => 1) (p + 1)
      rw [hsum, h3 (p + 1)]
      omega
    rw [hHN, sumToNat_cast]
    have hterm : ∀ n, n < p + 1 →
        a * (L - (n : Rat)) ≤ (((ratFloor (a * (L - (n : Rat)))).toNat + 1 : Nat) : Rat) := by
      intro n hn
      have hnp : (n : Rat) ≤ (p : Rat) := by
        have : n ≤ p := by omega
        exact_mod_cast this
      have hLn : 0 ≤ L - (n : Rat) := by
        have hflL := ratFloor_le L
        grind
      have haLn : 0 ≤ a * (L - (n : Rat)) := mul_nonneg (by grind) hLn
      have hfl_a : 0 ≤ ratFloor (a * (L - (n : Rat))) := ratFloor_nonneg haLn
      push_cast
      rw [toNat_cast_of_nonneg hfl_a]
      have hlt1 := lt_ratFloor_add_one (a * (L - (n : Rat)))
      grind
    have hsum_ge : sumToRat (fun n => a * (L - (n : Rat))) (p + 1) ≤
        sumToRat (fun n => (((ratFloor (a * (L - (n : Rat)))).toNat + 1 : Nat) : Rat)) (p + 1) :=
      sumToRat_le (p + 1) hterm
    rw [sumToRat_scale, sum_linear_wedge] at hsum_ge
    let t : Rat := L - (p : Rat)
    have ht0 : 0 ≤ t := by
      have hflL := ratFloor_le L
      grind
    have ht1 : t < 1 := by
      have hltL := lt_ratFloor_add_one L
      grind
    have htsq := t_minus_half_sq_le t ht0 ht1
    have hsq := wedge_square_identity (p : Rat) t
    have hy_eq : y = (p : Rat) + t + 1 / 2 := by grind
    have hfinal : (a / 2) * (y * y - 1 / 4) ≤
        a * (((p : Rat) + 1) * ((p : Rat) + 2 * t) / 2) := by
      have hsub : y * y - 1 / 4 ≤ ((p : Rat) + 1) * ((p : Rat) + 2 * t) := by
        rw [hsq, ← hy_eq]
        grind
      have := mul_nonneg (by grind : 0 ≤ a / 2) (by grind : 0 ≤ ((p : Rat) + 1) * ((p : Rat) + 2 * t) - (y * y - 1 / 4))
      grind
    grind

end SphericalWedges
