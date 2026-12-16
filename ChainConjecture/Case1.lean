/-
  ChainConjecture/Case1.lean

  Formalization of Theorem 4, Case 1 (q = 1, s = 2: Collapse-and-Merge).
  For ANY 2-connected block B* on k = r + 2 vertices (r >= 1) with cut vertices u1, u2,
  a single branch H1 = (t, m) (t >= 0, m >= 1, x1 = t + L(m)), and x2 >= x1,
  replacing B* by bridge u1-u2 and merging r into H1's end-attachment strictly decreases N(G).
-/
import ChainConjecture.Basic

namespace ChainConjecture

/-- Theorem 4, Case 1 (q = 1, s = 2):
    For all r >= 1, m >= 1, t >= 0, x2 >= t + L(m), and any 2-connected block parameters
    N1, N2 >= C(r+2, 2) + 1, c11 >= r + 1, c00 >= r, we have N_orig > N_new strictly. -/
theorem theorem4_case1
    {r m t x2 N1 N2 c11 c00 : Int}
    (hr : r ≥ 1) (hm : m ≥ 1) (ht : t ≥ 0)
    (hx2 : x2 ≥ t + L m)
    (hN1 : N1 ≥ binom2 (r + 2) + 1)
    (hN2 : N2 ≥ binom2 (r + 2) + 1)
    (hc11 : c11 ≥ r + 1)
    (hc00 : c00 ≥ r) :
    let x1 := t + L m
    let dL := L (m + r) - L m
    let dW := W (m + r) - W m
    let N_orig := c00 + N1 * x1 + N2 * x2 + c11 * (x1 - 1) * (x2 - 1) - c11
    let N_new := (x1 + dL) + x2 + (x1 + dL) * x2 + t * dL + dW
    N_orig > N_new := by
  intro x1 dL dW N_orig N_new
  have hLm := two_mul_L m
  have hLmr := two_mul_L (m + r)
  have hbin := two_mul_binom2 (r + 2)
  have hLm_ge2 : L m ≥ 2 := by
    have : 0 ≤ (m - 1) * (m + 2) := Int.mul_nonneg (by omega) (by omega)
    grind
  have hx1_ge2 : x1 ≥ 2 := by omega
  have hx2_ge2 : x2 ≥ 2 := by omega
  -- Step 1: Reduce N_orig to its lower bound using N1, N2, c11, c00 bounds
  have h_orig_lb :
      N_orig ≥ r + (binom2 (r + 2) + 1) * x1 + (binom2 (r + 2) + 1) * x2
        + (r + 1) * (x1 - 1) * (x2 - 1) - (r + 1) := by
    have h1 : 0 ≤ (N1 - (binom2 (r + 2) + 1)) * x1 := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ (N2 - (binom2 (r + 2) + 1)) * x2 := Int.mul_nonneg (by omega) (by omega)
    have h3 : 0 ≤ (x1 - 1) * (x2 - 1) - 1 := by
      have := int_mul_le_mul (by omega : (1 : Int) ≤ x1 - 1) (by omega : (1 : Int) ≤ x2 - 1) (by omega) (by omega)
      omega
    have h4 : 0 ≤ (c11 - (r + 1)) * ((x1 - 1) * (x2 - 1) - 1) := Int.mul_nonneg (by omega) h3
    grind
  -- Step 2: Coefficient of x2 in (orig_lb - N_new) is >= r*(t + 1) > 0, so reduce x2 to x1
  have hdL : 2 * dL = 2 * r * m + r * (r + 1) := by grind
  have hcoeff_x2 :
      (binom2 (r + 2) + 1) + (r + 1) * (x1 - 1) - (1 + x1 + dL) ≥ r * (t + 1) := by
    have hmm : 0 ≤ r * (m * (m - 1)) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    have h2 : 2 * ((binom2 (r + 2) + 1) + (r + 1) * (x1 - 1) - (1 + x1 + dL)) =
        2 * (r * (t + 1)) + r * (m * (m - 1)) := by grind
    omega
  have h_x2_ge_x1 :
      (r + (binom2 (r + 2) + 1) * x1 + (binom2 (r + 2) + 1) * x2
        + (r + 1) * (x1 - 1) * (x2 - 1) - (r + 1)) - N_new ≥
      (r + (binom2 (r + 2) + 1) * x1 + (binom2 (r + 2) + 1) * x1
        + (r + 1) * (x1 - 1) * (x1 - 1) - (r + 1))
        - ((x1 + dL) + x1 + (x1 + dL) * x1 + t * dL + dW) := by
    have hrt : 0 ≤ r * (t + 1) := Int.mul_nonneg (by omega) (by omega)
    have hmul : 0 ≤ ((binom2 (r + 2) + 1) + (r + 1) * (x1 - 1) - (1 + x1 + dL)) * (x2 - x1) :=
      Int.mul_nonneg (by omega) (by omega)
    grind
  -- Step 3: Simplify the x2 = x1 difference as a quadratic in t
  have hquad_id :
      (r + (binom2 (r + 2) + 1) * x1 + (binom2 (r + 2) + 1) * x1
        + (r + 1) * (x1 - 1) * (x1 - 1) - (r + 1))
        - ((x1 + dL) + x1 + (x1 + dL) * x1 + t * dL + dW) =
      r * (t * t) + r * (m * m - m + 2) * t
        + (r + (r * r + r) * L m + r * (L m * L m) - (L m + 1) * dL - dW) := by
    grind
  have ht2_nonneg : 0 ≤ r * (t * t) := Int.mul_nonneg (by omega) (int_sq_nonneg t)
  have ht1_nonneg : 0 ≤ r * (m * m - m + 2) * t := by
    have h1 : 0 ≤ m * (m - 1) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ m * m - m + 2 := by grind
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) h2) ht
  -- Step 4: Show the constant (t = 0) term is strictly positive
  have hconst_pos : r + (r * r + r) * L m + r * (L m * L m) - (L m + 1) * dL - dW > 0 := by
    by_cases hm1 : m = 1
    · subst hm1
      have hL1 : L 1 = 2 := by decide
      have hdW_le : dW ≤ dL := delta_W_le_delta_L_m1 hr
      grind
    · have hm2 : m ≥ 2 := by omega
      have hdW_le : dW ≤ dL + 1 := delta_W_le_delta_L_plus_1 hm hr
      have hLm_ge4 : L m ≥ 4 := by
        have : 6 ≤ m * (m + 1) := int_mul_le_mul hm2 (by omega : (3 : Int) ≤ m + 1) (by omega) (by omega)
        omega
      have h4id :
          4 * (r + (r * r + r) * L m + r * (L m * L m) - (L m + 2) * dL - 1) =
          4 * (r - 1) + 2 * (L m - 2) * (r * r + r)
            + r * (m * m * m * m + 3 * (m * m) + 4 - 8 * m) := by
        grind
      have hterm1 : 0 ≤ 2 * (L m - 2) * (r * r + r) := by
        have hr2 : 0 ≤ r * r := int_sq_nonneg r
        exact Int.mul_nonneg (by omega) (by omega)
      have hterm2 : 16 ≤ m * m * m * m + 3 * (m * m) + 4 - 8 * m := by
        let u := m - 2
        have hu : 0 ≤ u := by omega
        have hu2 : 0 ≤ u * u := int_sq_nonneg u
        have hu3 : 0 ≤ u * (u * u) := Int.mul_nonneg hu hu2
        have hu4 : 0 ≤ (u * u) * (u * u) := int_sq_nonneg (u * u)
        have hexp :
            m * m * m * m + 3 * (m * m) + 4 - 8 * m =
            16 + 36 * u + 27 * (u * u) + 8 * (u * (u * u)) + (u * u) * (u * u) := by
          grind
        omega
      have hterm3 : 16 * r ≤ r * (m * m * m * m + 3 * (m * m) + 4 - 8 * m) := by
        have := Int.mul_nonneg (by omega : 0 ≤ r) (by omega : 0 ≤ (m * m * m * m + 3 * (m * m) + 4 - 8 * m) - 16)
        grind
      have hdiff_dL : (L m + 2) * dL = (L m + 1) * dL + dL := by grind
      omega
  omega

end ChainConjecture
