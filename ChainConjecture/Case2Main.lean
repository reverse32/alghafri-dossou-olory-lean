/-
  ChainConjecture/Case2Main.lean

  Formalization of Theorem 4, Case 2, Step 2c:
  - Direct polynomial proof for s = 2 (all q >= 2): D_simp(1) >= 4 > 0
  - Base case q = 2, s = 3: 2 * D_simp(1) >= 6 > 0 (SOS + 17 positive monomials)
  - Inductive step q -> q + 1 (for s >= 3):
    * Algebraic proof for 4 * xs >= 3 * m + 17
    * Algebraic proof for q >= 7
    * Lean-verified DP check for 2 <= q <= 6, 4 * xs < 3 * m + 17 (in FiniteRegion.lean)
  - Combined Theorem 4 Case 2 theorem for s = 2.
-/
import ChainConjecture.Case2Bounds
import ChainConjecture.FiniteRegion

namespace ChainConjecture

/-- The simplified r = 1 lower bound D_simp(1) from Theorem 4, Step 2c. -/
def D_simp_1 (s T m S1star P xs : Int) : Int :=
  s * (s + 1) + 2
    + (binom2 (s + 1) - 1) * S1star
    + (binom2 (s + 1) + 1) * (xs - 1)
    + 2 * xs * (P - 1)
    - (xs + T + 1) * L (m + 1)
    - xs * T
    - binom2 T

theorem L_ge_2_of_ge_1 {m : Int} (hm : m ≥ 1) : L m ≥ 2 := by
  have h := two_mul_L m
  have h1 : 0 ≤ (m - 1) * (m + 2) := Int.mul_nonneg (by omega) (by omega)
  have h2 : m * (m + 1) = (m - 1) * (m + 2) + 2 := by grind
  omega

theorem L_sub_1_ge_self {m : Int} (hm : m ≥ 1) : L m - 1 ≥ m := by
  have h := two_mul_L m
  have h1 : 0 ≤ m * (m - 1) := Int.mul_nonneg (by omega) (by omega)
  have h2 : m * (m + 1) = m * (m - 1) + 2 * m := by grind
  omega

/-! ## Step 2c, Subcase s = 2 (direct for all q >= 2) -/

/-- For s = 2 and any q >= 2 (where xs = P, S1* = P - 1, T = 1 + t, m >= 2,
    P >= T + binom2(m + 1)), we have D_simp(1) >= 4 > 0 directly via a
    14-term strictly positive polynomial in (d, t, u). -/
theorem step2c_s2_direct
    {t m P : Int} (ht : t ≥ 0) (hm : m ≥ 2)
    (hP : P - 1 ≥ t + binom2 (m + 1)) :
    D_simp_1 2 (1 + t) m (P - 1) P P ≥ 4 := by
  unfold D_simp_1
  let u := m - 2
  let d := P - ((1 + t) + binom2 (m + 1))
  have hu : 0 ≤ u := by omega
  have hd : 0 ≤ d := by omega
  have hB3 : binom2 3 = 3 := by decide
  have hBm := two_mul_binom2 (m + 1)
  have hLM1 := two_mul_L (m + 1)
  have hBT := two_mul_binom2 (1 + t)
  have hid :
      4 * (2 * (2 + 1) + 2 + (binom2 (2 + 1) - 1) * (P - 1) + (binom2 (2 + 1) + 1) * (P - 1)
        + 2 * P * (P - 1) - (P + (1 + t) + 1) * L (m + 1) - P * (1 + t) - binom2 (1 + t)) =
      16 + 36 * u + 27 * (u * u) + 8 * (u * (u * u)) + (u * u) * (u * u)
        + 2 * t + 2 * (t * u) + 2 * (t * (u * u)) + 2 * (t * t)
        + 48 * d + 26 * (d * u) + 6 * (d * (u * u)) + 12 * (d * t) + 8 * (d * d) := by
    grind
  have hu2 : 0 ≤ u * u := int_sq_nonneg u
  have hu3 : 0 ≤ u * (u * u) := Int.mul_nonneg hu hu2
  have hu4 : 0 ≤ (u * u) * (u * u) := int_sq_nonneg (u * u)
  have htu : 0 ≤ t * u := Int.mul_nonneg ht hu
  have htu2 : 0 ≤ t * (u * u) := Int.mul_nonneg ht hu2
  have ht2 : 0 ≤ t * t := int_sq_nonneg t
  have hdu : 0 ≤ d * u := Int.mul_nonneg hd hu
  have hdu2 : 0 ≤ d * (u * u) := Int.mul_nonneg hd hu2
  have hdt : 0 ≤ d * t := Int.mul_nonneg hd ht
  have hd2 : 0 ≤ d * d := int_sq_nonneg d
  omega

/-! ## Step 2c, Subcase s >= 3: Base Case (q = 2, s = 3) -/

/-- Base case q = 2, s = 3: For any two branches (t1, m1), (t2, m2) with xs >= max(y1, y2),
    D_simp_1(3, 2+t1+t2, m1+m2, (y1-1)+(y2-1), y1*y2, xs) >= 3 > 0. -/
theorem step2c_q2_s3_base
    {t1 t2 m1 m2 xs : Int}
    (ht1 : t1 ≥ 0) (ht2 : t2 ≥ 0) (hm1 : m1 ≥ 1) (hm2 : m2 ≥ 1)
    (hxs : xs ≥ max (t1 + L m1) (t2 + L m2)) :
    D_simp_1 3 (2 + t1 + t2) (m1 + m2) ((t1 + L m1 - 1) + (t2 + L m2 - 1))
      ((t1 + L m1) * (t2 + L m2)) xs ≥ 3 := by
  unfold D_simp_1
  let L1 := L m1
  let L2 := L m2
  let y1 := t1 + L1
  let y2 := t2 + L2
  let u1 := L1 - 2
  let u2 := L2 - 2
  let T := 2 + t1 + t2
  have hB4 : binom2 4 = 6 := by decide
  have hL1 := two_mul_L m1
  have hL2 := two_mul_L m2
  have hLm := two_mul_L (m1 + m2 + 1)
  have hBT := two_mul_binom2 T
  have hu1 : 0 ≤ u1 := by have := L_ge_2_of_ge_1 hm1; omega
  have hu2 : 0 ≤ u2 := by have := L_ge_2_of_ge_1 hm2; omega
  have hm1_le : m1 ≤ L1 - 1 := L_sub_1_ge_self hm1
  have hm2_le : m2 ≤ L2 - 1 := L_sub_1_ge_self hm2
  have hm1m2_le : m1 * m2 ≤ (L1 - 1) * (L2 - 1) :=
    int_mul_le_mul hm1_le hm2_le (by omega) (by omega)
  have hLM1_ub : L (m1 + m2 + 1) ≤ L1 * L2 + L1 + L2 - 1 := by grind
  have h2xs_ge : 2 * xs ≥ y1 + y2 := by omega
  have hderiv_pos : (binom2 4 + 1) + 2 * (y1 * y2 - 1) - L (m1 + m2 + 1) - T ≥ 0 := by
    have h1 : 0 ≤ u1 * u2 := Int.mul_nonneg hu1 hu2
    have h2 : 0 ≤ t1 * t2 := Int.mul_nonneg ht1 ht2
    have h3 : 0 ≤ t1 * u2 := Int.mul_nonneg ht1 hu2
    have h4 : 0 ≤ t2 * u1 := Int.mul_nonneg ht2 hu1
    grind
  have hstep1 :
      2 * (3 * (3 + 1) + 2 + (binom2 (3 + 1) - 1) * ((t1 + L m1 - 1) + (t2 + L m2 - 1))
        + (binom2 (3 + 1) + 1) * (xs - 1) + 2 * xs * ((t1 + L m1) * (t2 + L m2) - 1)
        - (xs + (2 + t1 + t2) + 1) * L (m1 + m2 + 1) - xs * (2 + t1 + t2) - binom2 (2 + t1 + t2)) ≥
      28 + 10 * (y1 + y2 - 2) + 7 * (y1 + y2 - 2) + 2 * (y1 + y2) * (y1 * y2 - 1)
        - ((y1 + y2) + 2 * T + 2) * (L1 * L2 + L1 + L2 - 1) - (y1 + y2) * T - T * (T - 1) := by
    have hA : 0 ≤ (2 * xs - (y1 + y2)) * ((binom2 4 + 1) + 2 * (y1 * y2 - 1) - L (m1 + m2 + 1) - T) :=
      Int.mul_nonneg (by omega) hderiv_pos
    have hB : 0 ≤ ((y1 + y2) + 2 * T + 2) * ((L1 * L2 + L1 + L2 - 1) - L (m1 + m2 + 1)) :=
      Int.mul_nonneg (by omega) (by omega)
    grind
  have hsos_id :
      28 + 10 * (y1 + y2 - 2) + 7 * (y1 + y2 - 2) + 2 * (y1 + y2) * (y1 * y2 - 1)
        - ((y1 + y2) + 2 * T + 2) * (L1 * L2 + L1 + L2 - 1) - (y1 + y2) * T - T * (T - 1) =
      6 + (u1 - t1) * (u1 - t1) + (u2 - t2) * (u2 - t2) + t1 * t1 + t2 * t2
        + 9 * t1 + 9 * t2 + 12 * (t1 * t2)
        + 2 * (t1 * (t2 * t2)) + 2 * ((t1 * t1) * t2)
        + 6 * (u2 * t1) + 6 * (u1 * t2)
        + 4 * (u2 * (t1 * t2)) + 4 * (u1 * (t1 * t2))
        + 2 * (u2 * (t1 * t1)) + 2 * (u1 * (t2 * t2))
        + 2 * ((u2 * u2) * t1) + 2 * ((u1 * u1) * t2)
        + (u1 * u2) * t2 + (u1 * u2) * t1
        + u1 * (u2 * u2) + (u1 * u1) * u2 := by
    grind
  have h01 : 0 ≤ (u1 - t1) * (u1 - t1) := int_sq_nonneg _
  have h02 : 0 ≤ (u2 - t2) * (u2 - t2) := int_sq_nonneg _
  have h03 : 0 ≤ t1 * t1 := int_sq_nonneg _
  have h04 : 0 ≤ t2 * t2 := int_sq_nonneg _
  have h05 : 0 ≤ t1 * t2 := Int.mul_nonneg ht1 ht2
  have h06 : 0 ≤ t1 * (t2 * t2) := Int.mul_nonneg ht1 h04
  have h07 : 0 ≤ (t1 * t1) * t2 := Int.mul_nonneg h03 ht2
  have h08 : 0 ≤ u2 * t1 := Int.mul_nonneg hu2 ht1
  have h09 : 0 ≤ u1 * t2 := Int.mul_nonneg hu1 ht2
  have h10 : 0 ≤ u2 * (t1 * t2) := Int.mul_nonneg hu2 h05
  have h11 : 0 ≤ u1 * (t1 * t2) := Int.mul_nonneg hu1 h05
  have h12 : 0 ≤ u2 * (t1 * t1) := Int.mul_nonneg hu2 h03
  have h13 : 0 ≤ u1 * (t2 * t2) := Int.mul_nonneg hu1 h04
  have h14 : 0 ≤ (u2 * u2) * t1 := Int.mul_nonneg (int_sq_nonneg u2) ht1
  have h15 : 0 ≤ (u1 * u1) * t2 := Int.mul_nonneg (int_sq_nonneg u1) ht2
  have h16 : 0 ≤ (u1 * u2) * t2 := Int.mul_nonneg (Int.mul_nonneg hu1 hu2) ht2
  have h17 : 0 ≤ (u1 * u2) * t1 := Int.mul_nonneg (Int.mul_nonneg hu1 hu2) ht1
  have h18 : 0 ≤ u1 * (u2 * u2) := Int.mul_nonneg hu1 (int_sq_nonneg u2)
  have h19 : 0 ≤ (u1 * u1) * u2 := Int.mul_nonneg (int_sq_nonneg u1) hu2
  rw [hsos_id] at hstep1
  omega

/-! ## Step 2c, Subcase s >= 3: Inductive Step (q -> q + 1) -/

/-- Exact change Delta = D_simp_1(new) - D_simp_1(old) when adjoining a branch (tn, mn)
    with yn = tn + L(mn) <= xs and ds in {0, 1}. -/
theorem delta_D_simp_1_eq
    (s T m S1 P xs tn mn ds : Int) (hds : ds = 0 ∨ ds = 1) :
    D_simp_1 (s + ds) (T + (tn + ds)) (m + mn) (S1 + (tn + L mn - 1)) (P * (tn + L mn)) xs
      - D_simp_1 s T m S1 P xs =
      ((2 * xs * P + binom2 (s + ds + 1) - 1) * (tn + L mn - 1)
        + ds * (2 * (s + 1) + (s + 1) * (S1 + xs - 1)))
      - ((xs + T + 1) * (L (m + mn + 1) - L (m + 1))
        + (tn + ds) * (L (m + mn + 1) + xs + T) + binom2 (tn + ds)) := by
  unfold D_simp_1
  have hBs := two_mul_binom2 (s + 1)
  have hBsd := two_mul_binom2 (s + ds + 1)
  have hBT := two_mul_binom2 T
  have hBTd := two_mul_binom2 (T + (tn + ds))
  have hBdT := two_mul_binom2 (tn + ds)
  rcases hds with rfl | rfl <;> grind

/-- Shared helper: 2 * L(m + mn + 1) <= 4 * P + 4 * xs + 3 * m - 3 via AM-GM. -/
theorem two_mul_L_amgm_ub {m mn P xs : Int}
    (hmn : mn ≥ 1)
    (hP : P - 1 ≥ binom2 (m + 1))
    (hLmn_le : L mn ≤ xs) :
    2 * L (m + mn + 1) ≤ 4 * P + 4 * xs + 3 * m - 3 := by
  have hLmn := two_mul_L mn
  have hLmmn := two_mul_L (m + mn + 1)
  have hBm := two_mul_binom2 (m + 1)
  have hamgm : 0 ≤ (mn - (m + 1)) * (mn - (m + 1)) := int_sq_nonneg _
  have hmn_tri : mn * (mn + 1) ≤ 2 * (xs - 1) := by omega
  have hmn_sq : mn * mn ≤ mn * (mn + 1) := by
    have : mn * (mn + 1) = mn * mn + mn := by grind
    omega
  have hm_tri : m * (m + 1) ≤ 2 * (P - 1) := by
    have : (m + 1) * (m + 1 - 1) = m * (m + 1) := by grind
    omega
  have h4mn : 2 * (mn * (m + 1)) ≤ mn * mn + (m + 1) * (m + 1) := by
    have : (mn - (m + 1)) * (mn - (m + 1)) = mn * mn + (m + 1) * (m + 1) - 2 * (mn * (m + 1)) := by grind
    omega
  have hm1sq : (m + 1) * (m + 1) = m * (m + 1) + m + 1 := by grind
  have hexact :
      2 * L (m + mn + 1) = m * (m + 1) + 2 * m + 4 + mn * (mn + 1) + 2 * (mn * (m + 1)) := by
    have hpoly : (m + mn + 1) * (m + mn + 1 + 1) + 2 =
        m * (m + 1) + 2 * m + 4 + mn * (mn + 1) + 2 * (mn * (m + 1)) := by grind
    omega
  omega

/-- Inductive step (Case A: 4 * xs >= 3 * m + 17):
    Delta > 0 holds in one clean algebraic step for all q >= 2, s >= 3. -/
theorem step2c_ind_large_xs
    {s T m S1 P xs tn mn ds : Int}
    (hs : s ≥ 3) (hT_nonneg : T ≥ 2) (hm : m ≥ 2) (hS1 : S1 ≥ 2)
    (hP3 : P - 1 ≥ T - (s - 1) + binom2 (m + 1))
    (hT_ge_s1 : T ≥ s - 1)
    (hT_le : T + 1 ≤ P - 1)
    (hxs_le : 2 * xs ≤ P)
    (hxs_ge2 : xs ≥ 2)
    (htn : tn ≥ 0) (hmn : mn ≥ 1)
    (hyn_le : tn + L mn ≤ xs)
    (hds : ds = 0 ∨ ds = 1)
    (hlarge : 4 * xs ≥ 3 * m + 17) :
    D_simp_1 (s + ds) (T + (tn + ds)) (m + mn) (S1 + (tn + L mn - 1)) (P * (tn + L mn)) xs
      > D_simp_1 s T m S1 P xs := by
  have hdelta := delta_D_simp_1_eq s T m S1 P xs tn mn ds hds
  have hLmn := two_mul_L mn
  have hLm1 := two_mul_L (m + 1)
  have hLmmn := two_mul_L (m + mn + 1)
  have hBm := two_mul_binom2 (m + 1)
  have hBdT := two_mul_binom2 (tn + ds)
  have hLmn_ge2 : L mn ≥ 2 := L_ge_2_of_ge_1 hmn
  have hmn_le_L : mn ≤ L mn - 1 := L_sub_1_ge_self hmn
  have hap : tn + L mn - 1 ≥ 1 := by omega
  have hdT_le_ap : tn + ds ≤ tn + L mn - 1 := by rcases hds with rfl | rfl <;> omega
  have hdL_eq : 2 * (L (m + mn + 1) - L (m + 1)) = 2 * (mn * (m + 1)) + mn * (mn + 1) := by grind
  have hdL_nonneg : 0 ≤ L (m + mn + 1) - L (m + 1) := by
    have h1 : 0 ≤ mn * (m + 1) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ mn * (mn + 1) := Int.mul_nonneg (by omega) (by omega)
    omega
  have hdL_le : L (m + mn + 1) - L (m + 1) ≤ (tn + L mn - 1) * (m + 2) := by
    have h1 : mn * (m + 1) ≤ (tn + L mn - 1) * (m + 1) :=
      int_mul_le_mul (by omega) (by omega : m + 1 ≤ m + 1) (by omega) (by omega)
    have h2 : (tn + L mn - 1) * (m + 2) = (tn + L mn - 1) * (m + 1) + (tn + L mn - 1) := by grind
    omega
  have hterm1 : 2 * ((xs + T + 1) * (L (m + mn + 1) - L (m + 1))) ≤
      (3 * P) * ((tn + L mn - 1) * (m + 2)) := by
    have h1 : 2 * (xs + T + 1) ≤ 3 * P := by omega
    have h3 : (2 * (xs + T + 1)) * (L (m + mn + 1) - L (m + 1)) ≤
        (3 * P) * ((tn + L mn - 1) * (m + 2)) :=
      int_mul_le_mul h1 hdL_le (by omega) hdL_nonneg
    have h4 : 2 * ((xs + T + 1) * (L (m + mn + 1) - L (m + 1))) =
        (2 * (xs + T + 1)) * (L (m + mn + 1) - L (m + 1)) := by grind
    omega
  have hLmmn_ub : 2 * L (m + mn + 1) ≤ 4 * P + 4 * xs + 3 * m - 3 :=
    two_mul_L_amgm_ub hmn (by omega) (by omega)
  have hm_le_halfP : 2 * m ≤ P := by
    have hmq : 0 ≤ (m - 1) * (m - 2) := Int.mul_nonneg (by omega) (by omega)
    have hid : (m + 1) * (m + 1 - 1) = (m - 1) * (m - 2) + 4 * m - 2 := by grind
    omega
  have hdT_le_xs : tn + ds ≤ xs - 1 := by omega
  have hterm2_fac : 2 * (L (m + mn + 1) + xs + T) + ((tn + ds) - 1) ≤ 11 * P - 9 := by omega
  have hdT_nonneg : 0 ≤ tn + ds := by rcases hds with rfl | rfl <;> omega
  have hLmmn_ge2 : L (m + mn + 1) ≥ 2 := L_ge_2_of_ge_1 (by omega)
  have hterm2 : 2 * ((tn + ds) * (L (m + mn + 1) + xs + T) + binom2 (tn + ds)) ≤
      (tn + L mn - 1) * (11 * P - 9) := by
    have h1 : (tn + ds) * (2 * (L (m + mn + 1) + xs + T) + ((tn + ds) - 1)) ≤
        (tn + L mn - 1) * (11 * P - 9) :=
      int_mul_le_mul hdT_le_ap hterm2_fac hdT_nonneg (by omega)
    have h2 : 2 * ((tn + ds) * (L (m + mn + 1) + xs + T) + binom2 (tn + ds)) =
        (tn + ds) * (2 * (L (m + mn + 1) + xs + T) + ((tn + ds) - 1)) := by grind
    omega
  have hPap : 0 ≤ P * (tn + L mn - 1) := Int.mul_nonneg (by omega) (by omega)
  have hcmp : (3 * m + 17) * (P * (tn + L mn - 1)) ≤ (4 * xs) * (P * (tn + L mn - 1)) :=
    int_mul_le_mul hlarge (by omega : P * (tn + L mn - 1) ≤ P * (tn + L mn - 1)) (by omega) hPap
  have hBs : binom2 (s + ds + 1) ≥ 6 := by
    have h1 := two_mul_binom2 (s + ds + 1)
    have h2 : s + ds + 1 ≥ 4 := by rcases hds with rfl | rfl <;> omega
    have h3 : (s + ds + 1) * (s + ds) ≥ 12 :=
      int_mul_le_mul h2 (by omega : (3 : Int) ≤ s + ds) (by omega) (by omega)
    have h4 : (s + ds + 1) * (s + ds + 1 - 1) = (s + ds + 1) * (s + ds) := by grind
    omega
  have hds_nonneg : 0 ≤ ds * (2 * (s + 1) + (s + 1) * (S1 + xs - 1)) := by
    rcases hds with rfl | rfl
    · simp
    · have : 0 ≤ (s + 1) * (S1 + xs - 1) := Int.mul_nonneg (by omega) (by omega)
      omega
  have hBs_ap : 0 ≤ (binom2 (s + ds + 1) - 1) * (tn + L mn - 1) :=
    Int.mul_nonneg (by omega) (by omega)
  have halg : (3 * P) * ((tn + L mn - 1) * (m + 2)) + (tn + L mn - 1) * (11 * P - 9) =
      (3 * m + 17) * (P * (tn + L mn - 1)) - 9 * (tn + L mn - 1) := by grind
  have halg2 : (4 * xs) * (P * (tn + L mn - 1)) = 2 * ((2 * xs * P) * (tn + L mn - 1)) := by grind
  have halg3 : (2 * xs * P + binom2 (s + ds + 1) - 1) * (tn + L mn - 1) =
      (2 * xs * P) * (tn + L mn - 1) + (binom2 (s + ds + 1) - 1) * (tn + L mn - 1) := by grind
  omega

/-- Helper for q >= 7: 98 * (2^(q - 1))^2 >= 81 * q^2 * (q + 1)^2. -/
theorem pow2_sq_q_ge_7 (q : Nat) (hq : q ≥ 7) :
    98 * ((2 : Int) ^ (q - 1)) * ((2 : Int) ^ (q - 1)) ≥
      81 * ((q : Int) * (q : Int)) * (((q : Int) + 1) * ((q : Int) + 1)) := by
  induction q with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 6
    · subst hk; decide
    · have hk7 : k ≥ 7 := by omega
      have ih' := ih hk7
      have hpow : (2 : Int) ^ (k + 1 - 1) = 2 * (2 : Int) ^ (k - 1) := by
        have heq : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [heq, Int.pow_succ]; grind
      rw [hpow]
      have hrat : 4 * ((k : Int) * (k : Int)) ≥ ((k : Int) + 2) * ((k : Int) + 2) := by
        have : 0 ≤ (3 * (k : Int) - 2) * ((k : Int) - 2) := Int.mul_nonneg (by omega) (by omega)
        grind
      have hk1sq : 0 ≤ 81 * (((k : Int) + 1) * ((k : Int) + 1)) :=
        Int.mul_nonneg (by omega) (int_sq_nonneg _)
      have hmul := Int.mul_nonneg hk1sq
        (by omega : 0 ≤ 4 * ((k : Int) * (k : Int)) - ((k : Int) + 2) * ((k : Int) + 2))
      grind

/-- AM-GM bound for q >= 7: xs * 2^(q - 1) >= (q + 1) * (m + 2). -/
theorem amgm_q_ge_7 {q : Nat} {m m_max xs : Int}
    (hq : q ≥ 7) (hm : m ≥ (q : Int)) (hmm : (q : Int) * m_max ≥ m)
    (hxs : xs ≥ L m_max) :
    xs * ((2 : Int) ^ (q - 1)) ≥ ((q : Int) + 1) * (m + 2) := by
  let p := (2 : Int) ^ (q - 1)
  have hp : p ≥ 64 := by
    have : ∀ n : Nat, n ≥ 6 → (2 : Int) ^ n ≥ 64 := by
      intro n hn; induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 5
        · subst hk; decide
        · have := ih (by omega); rw [Int.pow_succ]; omega
    exact this (q - 1) (by omega)
  have hL := two_mul_L m_max
  have hm_max_nonneg : m_max ≥ 0 := by
    by_cases hneg : m_max ≥ 0
    · exact hneg
    · have := Int.mul_nonneg (by omega : (0 : Int) ≤ q) (by omega : 0 ≤ -m_max - 1)
      grind
  have hq2_pos : (q : Int) * (q : Int) ≥ 49 :=
    int_mul_le_mul (by omega : (7 : Int) ≤ q) (by omega : (7 : Int) ≤ q) (by omega) (by omega)
  have hq2_m2 : (q : Int) * (q : Int) * (m_max * m_max) ≥ m * m := by
    have h1 := int_mul_le_mul hmm hmm (by omega) (by omega)
    grind
  have h2xs : 2 * xs ≥ m_max * m_max + 2 := by
    have : m_max * (m_max + 1) = m_max * m_max + m_max := by grind
    omega
  have hmain : (q : Int) * (q : Int) * (2 * xs) ≥ m * m + 2 * ((q : Int) * (q : Int)) := by
    have := Int.mul_nonneg (by omega : 0 ≤ (q : Int) * (q : Int))
      (by omega : 0 ≤ 2 * xs - (m_max * m_max + 2))
    grind
  have h7_9 : 9 * m ≥ 7 * (m + 2) := by omega
  have hpow7 := pow2_sq_q_ge_7 q hq
  have hsq : 0 ≤ (7 * p * m - 9 * ((q : Int) * (q : Int)) * ((q : Int) + 1)) *
      (7 * p * m - 9 * ((q : Int) * (q : Int)) * ((q : Int) + 1)) := int_sq_nonneg _
  have h1 : 49 * (p * p) * ((q : Int) * (q : Int) * (2 * xs)) ≥
      49 * (p * p) * (m * m + 2 * ((q : Int) * (q : Int))) := by
    have hp2 : 0 ≤ p * p := int_sq_nonneg p
    have := Int.mul_nonneg (by omega : 0 ≤ 49 * (p * p))
      (by omega : 0 ≤ (q : Int) * (q : Int) * (2 * xs) - (m * m + 2 * ((q : Int) * (q : Int))))
    grind
  have h2 : (98 * p * p) * ((q : Int) * (q : Int)) ≥
      (81 * ((q : Int) * (q : Int)) * (((q : Int) + 1) * ((q : Int) + 1))) * ((q : Int) * (q : Int)) := by
    have h98 : 98 * p * p ≥ 81 * ((q : Int) * (q : Int)) * (((q : Int) + 1) * ((q : Int) + 1)) := hpow7
    have := Int.mul_nonneg (by omega : 0 ≤ (q : Int) * (q : Int))
      (by omega : 0 ≤ 98 * p * p - 81 * ((q : Int) * (q : Int)) * (((q : Int) + 1) * ((q : Int) + 1)))
    grind
  have h3 : (14 * p * ((q : Int) * (q : Int))) * (7 * xs * p - 9 * ((q : Int) + 1) * m) ≥ 0 := by
    grind
  have h14pq2 : 14 * p * ((q : Int) * (q : Int)) > 0 := Int.mul_pos (by omega) (by omega)
  have h7xsp : 7 * xs * p ≥ 9 * ((q : Int) + 1) * m := by
    by_cases hge : 7 * xs * p ≥ 9 * ((q : Int) + 1) * m
    · exact hge
    · have := Int.mul_pos h14pq2 (by omega : 9 * ((q : Int) + 1) * m - 7 * xs * p > 0)
      grind
  have h9_7 : 9 * ((q : Int) + 1) * m ≥ 7 * (((q : Int) + 1) * (m + 2)) := by
    have := Int.mul_nonneg (by omega : (0 : Int) ≤ (q : Int) + 1) (by omega : 0 ≤ 9 * m - 7 * (m + 2))
    grind
  have h7_div : 7 * (xs * p) ≥ 7 * (((q : Int) + 1) * (m + 2)) := by grind
  change xs * p ≥ ((q : Int) + 1) * (m + 2)
  omega

/-- Inductive step (Case B: q >= 7): Delta > 0 holds algebraically for all q >= 7. -/
theorem step2c_ind_q_ge_7
    {q : Nat} {s t m S1 P xs m_max tn mn ds : Int}
    (hq : q ≥ 7) (hs : s ≥ 3) (hsq : s ≤ (q : Int) + 1)
    (ht : t ≥ 0) (hm : m ≥ (q : Int)) (hS1 : S1 ≥ 2)
    (hP3 : P - 1 ≥ t + binom2 (m + 1))
    (hP4 : P ≥ ((2 : Int) ^ (q - 1)) * (t + m + 2 - (q : Int)))
    (hP_xs : P ≥ ((2 : Int) ^ (q - 1)) * xs)
    (hxs_ge2 : xs ≥ 2)
    (hmm : (q : Int) * m_max ≥ m)
    (hxs_L : xs ≥ L m_max)
    (htn : tn ≥ 0) (hmn : mn ≥ 1)
    (hyn_le : tn + L mn ≤ xs)
    (hds : ds = 0 ∨ ds = 1) :
    D_simp_1 (s + ds) (((s - 1) + t) + (tn + ds)) (m + mn) (S1 + (tn + L mn - 1)) (P * (tn + L mn)) xs
      > D_simp_1 s ((s - 1) + t) m S1 P xs := by
  let p := (2 : Int) ^ (q - 1)
  have hdelta := delta_D_simp_1_eq s ((s - 1) + t) m S1 P xs tn mn ds hds
  have hp_ge64 : p ≥ 64 := by
    have : ∀ n : Nat, n ≥ 6 → (2 : Int) ^ n ≥ 64 := by
      intro n hn; induction n with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 5
        · subst hk; decide
        · have := ih (by omega); rw [Int.pow_succ]; omega
    exact this (q - 1) (by omega)
  have hLmn := two_mul_L mn
  have hLm1 := two_mul_L (m + 1)
  have hLmmn := two_mul_L (m + mn + 1)
  have hBm := two_mul_binom2 (m + 1)
  have hBdT := two_mul_binom2 (tn + ds)
  have hLmn_ge2 : L mn ≥ 2 := L_ge_2_of_ge_1 hmn
  have hmn_le_L : mn ≤ L mn - 1 := L_sub_1_ge_self hmn
  have hap : tn + L mn - 1 ≥ 1 := by omega
  have hdT_le_ap : tn + ds ≤ tn + L mn - 1 := by rcases hds with rfl | rfl <;> omega
  have hdT_nonneg : 0 ≤ tn + ds := by rcases hds with rfl | rfl <;> omega
  have hdL_eq : 2 * (L (m + mn + 1) - L (m + 1)) = 2 * (mn * (m + 1)) + mn * (mn + 1) := by grind
  have hdL_nonneg : 0 ≤ L (m + mn + 1) - L (m + 1) := by
    have h1 : 0 ≤ mn * (m + 1) := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ mn * (mn + 1) := Int.mul_nonneg (by omega) (by omega)
    omega
  have hdL_le : L (m + mn + 1) - L (m + 1) ≤ (tn + L mn - 1) * (m + 2) := by
    have h1 : mn * (m + 1) ≤ (tn + L mn - 1) * (m + 1) :=
      int_mul_le_mul (by omega) (by omega : m + 1 ≤ m + 1) (by omega) (by omega)
    have h2 : (tn + L mn - 1) * (m + 2) = (tn + L mn - 1) * (m + 1) + (tn + L mn - 1) := by grind
    omega
  have hP_ge_t2 : P ≥ p * (t + 2) := by
    have hP4' : P ≥ p * (t + m + 2 - (q : Int)) := hP4
    have h1 : 0 ≤ p * (m - (q : Int)) := Int.mul_nonneg (by omega) (by omega)
    have h2 : p * (t + m + 2 - (q : Int)) = p * (t + 2) + p * (m - (q : Int)) := by grind
    omega
  have hP_ge_128 : P ≥ 128 := by
    have hP_xs' : P ≥ p * xs := hP_xs
    have := int_mul_le_mul hp_ge64 hxs_ge2 (by omega) (by omega)
    omega
  have hP_ge_4m : P ≥ 4 * m := by
    have h1 : 0 ≤ m * (m - 7) := Int.mul_nonneg (by omega) (by omega)
    have h2 : (m + 1) * (m + 1 - 1) = m * (m - 7) + 8 * m := by grind
    omega
  have hP_ge_2m2 : P ≥ 2 * (m + 2) := by omega
  have h1a : 2 * (xs * (m + 2)) ≤ xs * P := by
    have := Int.mul_nonneg (by omega : 0 ≤ xs) (by omega : 0 ≤ P - 2 * (m + 2))
    grind
  have hamgm7 : xs * p ≥ ((q : Int) + 1) * (m + 2) := amgm_q_ge_7 hq hm hmm hxs_L
  have h2T1 : 2 * (((s - 1) + t) + 1) ≤ ((q : Int) + 1) * (t + 2) := by
    have h1 : 0 ≤ ((q : Int) - 1) * t := Int.mul_nonneg (by omega) ht
    have h2 : ((q : Int) + 1) * (t + 2) = 2 * ((q : Int) + 1 + t) + ((q : Int) - 1) * t := by grind
    omega
  have h1b : 2 * ((((s - 1) + t) + 1) * (m + 2)) ≤ xs * P := by
    have hA : (2 * (((s - 1) + t) + 1)) * (m + 2) ≤ (((q : Int) + 1) * (t + 2)) * (m + 2) :=
      int_mul_le_mul h2T1 (by omega : m + 2 ≤ m + 2) (by omega) (by omega)
    have hB : (((q : Int) + 1) * (m + 2)) * (t + 2) ≤ (xs * p) * (t + 2) :=
      int_mul_le_mul hamgm7 (by omega : t + 2 ≤ t + 2) (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have hC : xs * (p * (t + 2)) ≤ xs * P :=
      int_mul_le_mul (by omega : xs ≤ xs) hP_ge_t2 (by omega) (Int.mul_nonneg (by omega) (by omega))
    have hE1 : (2 * (((s - 1) + t) + 1)) * (m + 2) = 2 * ((((s - 1) + t) + 1) * (m + 2)) := by grind
    have hE2 : (((q : Int) + 1) * (t + 2)) * (m + 2) = (((q : Int) + 1) * (m + 2)) * (t + 2) := by grind
    have hE3 : (xs * p) * (t + 2) = xs * (p * (t + 2)) := by grind
    omega
  have hterm1 : (xs + ((s - 1) + t) + 1) * (L (m + mn + 1) - L (m + 1)) ≤
      xs * P * (tn + L mn - 1) := by
    have h1 : (xs + ((s - 1) + t) + 1) * (m + 2) ≤ xs * P := by
      have hE : (xs + ((s - 1) + t) + 1) * (m + 2) = xs * (m + 2) + (((s - 1) + t) + 1) * (m + 2) := by grind
      omega
    have h3 : (xs + ((s - 1) + t) + 1) * (L (m + mn + 1) - L (m + 1)) ≤
        (xs + ((s - 1) + t) + 1) * ((tn + L mn - 1) * (m + 2)) :=
      int_mul_le_mul (by omega : xs + ((s - 1) + t) + 1 ≤ xs + ((s - 1) + t) + 1) hdL_le (by omega) hdL_nonneg
    have h4 : ((xs + ((s - 1) + t) + 1) * (m + 2)) * (tn + L mn - 1) ≤ (xs * P) * (tn + L mn - 1) :=
      int_mul_le_mul h1 (by omega : tn + L mn - 1 ≤ tn + L mn - 1) (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have h5 : (xs + ((s - 1) + t) + 1) * ((tn + L mn - 1) * (m + 2)) =
        ((xs + ((s - 1) + t) + 1) * (m + 2)) * (tn + L mn - 1) := by grind
    omega
  have hT_le_P : ((s - 1) + t) + 1 ≤ P - 1 := by
    have hbm := binom2_succ_sub_m m
    have : m * (m - 1) ≥ 42 :=
      int_mul_le_mul (by omega : (7 : Int) ≤ m) (by omega : (6 : Int) ≤ m - 1) (by omega) (by omega)
    omega
  have hterm2_fac : 2 * (L (m + mn + 1) + xs + ((s - 1) + t)) + ((tn + ds) - 1) ≤ 2 * xs * P := by
    by_cases hxs5 : xs ≥ 5
    · have hLmmn_ub : 2 * L (m + mn + 1) ≤ 4 * P + 4 * xs + 3 * m - 3 :=
        two_mul_L_amgm_ub hmn (by omega) (by omega)
      have h64xs : 64 * xs ≤ P := by
        have := Int.mul_nonneg (by omega : 0 ≤ p - 64) (by omega : 0 ≤ xs)
        grind
      have h10P : 10 * P ≤ 2 * xs * P := by
        have := Int.mul_nonneg (by omega : 0 ≤ 2 * xs - 10) (by omega : 0 ≤ P)
        grind
      have hdT_le_xs : tn + ds ≤ xs - 1 := by omega
      omega
    · have hmn_le2 : mn ≤ 2 := by
        by_cases hle : mn ≤ 2
        · exact hle
        · have hmn3 : mn ≥ 3 := by omega
          have : mn * (mn + 1) ≥ 12 :=
            int_mul_le_mul hmn3 (by omega : (4 : Int) ≤ mn + 1) (by omega) (by omega)
          omega
      have hLmmn_le : L (m + mn + 1) ≤ P + 3 * m + 6 := by
        have h1 : (m + mn + 1) * (m + mn + 1 + 1) ≤ (m + 3) * (m + 4) :=
          int_mul_le_mul (by omega) (by omega) (by omega) (by omega)
        have h2 : (m + 3) * (m + 4) = (m + 1) * (m + 1 - 1) + 6 * m + 12 := by grind
        omega
      have hp_ge_8q1 : p ≥ 8 * ((q : Int) + 1) := by
        have : ∀ n : Nat, n ≥ 7 → (2 : Int) ^ (n - 1) ≥ 8 * ((n : Int) + 1) := by
          intro n hn; induction n with
          | zero => omega
          | succ k ih =>
            by_cases hk : k = 6
            · subst hk; decide
            · have ih' := ih (by omega)
              have hpow : (2 : Int) ^ (k + 1 - 1) = 2 * (2 : Int) ^ (k - 1) := by
                have heq : k + 1 - 1 = (k - 1) + 1 := by omega
                rw [heq, Int.pow_succ]; grind
              rw [hpow]; omega
        exact this q hq
      have h8T : 16 * (((s - 1) + t) + 1) ≤ P := by
        have h1 : (8 * ((q : Int) + 1)) * (t + 2) ≤ p * (t + 2) :=
          int_mul_le_mul hp_ge_8q1 (by omega : t + 2 ≤ t + 2) (by omega) (by omega)
        have h2 : (8 * ((q : Int) + 1)) * (t + 2) = 8 * (((q : Int) + 1) * (t + 2)) := by grind
        omega
      have h4P : 4 * P ≤ 2 * xs * P := by
        have := Int.mul_nonneg (by omega : 0 ≤ 2 * xs - 4) (by omega : 0 ≤ P)
        grind
      have hdT_le_xs : tn + ds ≤ xs - 1 := by omega
      omega
  have hLmmn_ge2 : L (m + mn + 1) ≥ 2 := L_ge_2_of_ge_1 (by omega)
  have hterm2 : (tn + ds) * (L (m + mn + 1) + xs + ((s - 1) + t)) + binom2 (tn + ds) ≤
      xs * P * (tn + L mn - 1) := by
    have h1 : (tn + ds) * (2 * (L (m + mn + 1) + xs + ((s - 1) + t)) + ((tn + ds) - 1)) ≤
        (tn + L mn - 1) * (2 * xs * P) :=
      int_mul_le_mul hdT_le_ap hterm2_fac hdT_nonneg (by omega)
    have h2 : 2 * ((tn + ds) * (L (m + mn + 1) + xs + ((s - 1) + t)) + binom2 (tn + ds)) =
        (tn + ds) * (2 * (L (m + mn + 1) + xs + ((s - 1) + t)) + ((tn + ds) - 1)) := by grind
    have h3 : (tn + L mn - 1) * (2 * xs * P) = 2 * (xs * P * (tn + L mn - 1)) := by grind
    omega
  have hBs : binom2 (s + ds + 1) ≥ 6 := by
    have h1 := two_mul_binom2 (s + ds + 1)
    have h2 : s + ds + 1 ≥ 4 := by rcases hds with rfl | rfl <;> omega
    have h3 : (s + ds + 1) * (s + ds) ≥ 12 :=
      int_mul_le_mul h2 (by omega : (3 : Int) ≤ s + ds) (by omega) (by omega)
    have h4 : (s + ds + 1) * (s + ds + 1 - 1) = (s + ds + 1) * (s + ds) := by grind
    omega
  have hds_nonneg : 0 ≤ ds * (2 * (s + 1) + (s + 1) * (S1 + xs - 1)) := by
    rcases hds with rfl | rfl
    · simp
    · have : 0 ≤ (s + 1) * (S1 + xs - 1) := Int.mul_nonneg (by omega) (by omega)
      omega
  have hBs_pos : (binom2 (s + ds + 1) - 1) * (tn + L mn - 1) ≥ 5 := by
    have := int_mul_le_mul (by omega : (5 : Int) ≤ binom2 (s + ds + 1) - 1) hap (by omega) (by omega)
    omega
  have halg : (2 * xs * P + binom2 (s + ds + 1) - 1) * (tn + L mn - 1) =
      2 * (xs * P * (tn + L mn - 1)) + (binom2 (s + ds + 1) - 1) * (tn + L mn - 1) := by grind
  omega

/-! ## Combined Theorem 4, Case 2 (s = 2) -/

/-- Complete Theorem 4, Case 2 for s = 2 (and any q >= 2):
    Combines Step 2a (monotonicity in xs), Step 2b (D(r) >= D(1)),
    and Step 2c (D_simp_1 >= 4 > 0) to prove N_orig > N_new strictly. -/
theorem theorem4_case2_s2
    {q : Nat} {r m t P xs Wsum m_max : Int}
    (hq : q ≥ 2) (hr : r ≥ 1) (hm : m ≥ (q : Int)) (ht : t ≥ 0)
    (hW : Wsum ≥ 0)
    (hP3 : P - 1 ≥ t + binom2 (m + 1))
    (hP4 : P ≥ ((2 : Int) ^ (q - 1)) * (t + m + 2 - (q : Int)))
    (hxs : xs ≥ P)
    (hmm : (q : Int) * m_max ≥ m)
    (hP_L : P ≥ L m_max) :
    let k := 2 + r
    let T := 1 + t
    let M := r + m
    let S1 := P - 1
    let B0 := (k * (k - 1) + 1) + (binom2 k + 1) * S1 + (r + 1) * (P - 1 - S1) + Wsum
    let B1 := binom2 k + 1 + (2 - 2) * S1 + (r + 1) * (P - 1)
    let Nnew := (xs - 1) * (T + L M) + T + L M + (L M - 1) + binom2 T + T * L M
    B0 + (xs - 1) * B1 > Nnew := by
  intro k T M S1 B0 B1 Nnew
  have hbm := binom2_succ_sub_m m
  have hmm2 : m * (m - 1) ≥ 2 :=
    int_mul_le_mul (by omega : (2 : Int) ≤ m) (by omega : (1 : Int) ≤ m - 1) (by omega) (by omega)
  have hP_ge4 : P ≥ 4 := by omega
  have hS1_ge : S1 ≥ t + (q : Int) := by omega
  have hmono : B1 - (T + L M) ≥ 2 * r :=
    step2a_monotone_xs (by omega) hr (by omega) ht (by omega) hP3
  have hred_xs :
      (B0 + (xs - 1) * B1) - Nnew ≥
      (B0 + (P - 1) * B1) - ((P - 1) * (T + L M) + T + L M + (L M - 1) + binom2 T + T * L M) := by
    have := Int.mul_nonneg (by omega : 0 ≤ xs - P) (by omega : 0 ≤ B1 - (T + L M))
    grind
  have hP_ge_m : q = 2 → P ≥ m := by intro _; omega
  have hred_r := step2b_D_ge_D1 (q := q) (s := 2) (r := r) (m := m) (t := t)
    (S1 := S1) (P := P) (xs := P) (Wsum := Wsum) (m_max := m_max)
    hq (by omega) (by omega) hr hm ht hS1_ge hP3 hP4 (by omega) hP_ge_m hmm hP_L
  dsimp only at hred_r
  have h21 : (2 : Int) - 1 + t = T := by omega
  rw [h21] at hred_r
  have hD1_ge : D_simp_1 2 (1 + t) m (P - 1) P P ≥ 4 := step2c_s2_direct ht (by omega) hP3
  have hconnect :
      (((2 + 1) * (2 + 1 - 1) + 1) + (binom2 (2 + 1) + 1) * S1 + (1 + 1) * (P - 1 - S1) + Wsum
        + (P - 1) * (binom2 (2 + 1) + 1 + (2 - 2) * S1 + (1 + 1) * (P - 1)))
        - ((P - 1) * (T + L (1 + m)) + T + L (1 + m) + (L (1 + m) - 1) + binom2 T + T * L (1 + m))
      = D_simp_1 2 (1 + t) m (P - 1) P P + Wsum := by
    unfold D_simp_1
    have hL1m : L (1 + m) = L (m + 1) := by congr 1; omega
    rw [hL1m]
    grind
  have h_eq_lhs :
      (B0 + (P - 1) * B1) - ((P - 1) * (T + L M) + T + L M + (L M - 1) + binom2 T + T * L M) =
      ((2 + r) * (2 + r - 1) + 1 + (binom2 (2 + r) + 1) * S1 + (r + 1) * (P - 1 - S1) + Wsum
        + (P - 1) * (binom2 (2 + r) + 1 + (2 - 2) * S1 + (r + 1) * (P - 1)))
        - ((P - 1) * (T + L (r + m)) + T + L (r + m) + (L (r + m) - 1) + binom2 T + T * L (r + m)) := rfl
  omega

end ChainConjecture
