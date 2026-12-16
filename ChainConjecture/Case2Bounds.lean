/-
  ChainConjecture/Case2Bounds.lean

  Formalization of Theorem 4, Case 2 (q >= 2: Single-Path Collapse),
  covering the list-based branch inequalities (2)-(5), Step 2a (monotonicity in x_s),
  and Step 2b (quadratic expansion D(r) = C2*r^2 + C1*r + C0 with C2 >= 0, C1 > 0).
-/
import ChainConjecture.Basic

namespace ChainConjecture

/-- A simple-path branch attached to B* \ {u_s}:
    t >= 0 bridges and m >= 1 non-cut vertices in its end-attachment. -/
structure Branch where
  t : Int
  m : Int
  ht : t ≥ 0
  hm : m ≥ 1

def Branch.y (b : Branch) : Int := b.t + L b.m

theorem Branch.L_ge_2 (b : Branch) : L b.m ≥ 2 := by
  have h := two_mul_L b.m
  have h1 : 0 ≤ (b.m - 1) * (b.m + 2) :=
    Int.mul_nonneg (by have := b.hm; omega) (by have := b.hm; omega)
  grind

theorem Branch.y_ge_2 (b : Branch) : b.y ≥ 2 := by
  unfold Branch.y
  have := b.L_ge_2
  have := b.ht
  omega

theorem Branch.L_sub_1_ge_m (b : Branch) : L b.m - 1 ≥ b.m := by
  have h := two_mul_L b.m
  have h1 : 0 ≤ b.m * (b.m - 1) :=
    Int.mul_nonneg (by have := b.hm; omega) (by have := b.hm; omega)
  grind

theorem binom2_succ_sub_m (m : Int) :
    2 * (binom2 (m + 1) - m) = m * (m - 1) := by
  have h := two_mul_binom2 (m + 1)
  grind

theorem pow2_pos (n : Nat) : (2 : Int) ^ n ≥ 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Int.pow_succ]; omega

theorem pow2_ge_4 {n : Nat} (hn : n ≥ 2) : (2 : Int) ^ n ≥ 4 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; decide
    · have := ih (by omega); rw [Int.pow_succ]; omega

def totalT : List Branch → Int
  | [] => 0
  | b :: bs => b.t + totalT bs

def totalM : List Branch → Int
  | [] => 0
  | b :: bs => b.m + totalM bs

def prodY : List Branch → Int
  | [] => 1
  | b :: bs => b.y * prodY bs

def sumA : List Branch → Int
  | [] => 0
  | b :: bs => (b.y - 1) + sumA bs

def maxY : List Branch → Int
  | [] => 0
  | b :: bs => max b.y (maxY bs)

def maxM : List Branch → Int
  | [] => 0
  | b :: bs => max b.m (maxM bs)

theorem totalT_nonneg (bs : List Branch) : totalT bs ≥ 0 := by
  induction bs with
  | nil => simp [totalT]
  | cons b bs ih => simp [totalT]; have := b.ht; omega

theorem totalM_ge_len (bs : List Branch) : totalM bs ≥ (bs.length : Int) := by
  induction bs with
  | nil => simp [totalM]
  | cons b bs ih => simp [totalM]; have := b.hm; omega

theorem sumA_ge_T_plus_M (bs : List Branch) : sumA bs ≥ totalT bs + totalM bs := by
  induction bs with
  | nil => simp [sumA, totalT, totalM]
  | cons b bs ih =>
    simp [sumA, totalT, totalM, Branch.y]
    have := b.L_sub_1_ge_m
    omega

theorem prodY_pos (bs : List Branch) : prodY bs ≥ 1 := by
  induction bs with
  | nil => simp [prodY]
  | cons b bs ih =>
    simp [prodY]
    have hy := b.y_ge_2
    have := int_mul_le_mul (by omega : (2 : Int) ≤ b.y) ih (by omega) (by omega)
    omega

theorem totalM_le_len_mul_maxM (bs : List Branch) :
    totalM bs ≤ (bs.length : Int) * maxM bs := by
  induction bs with
  | nil => simp [totalM, maxM]
  | cons b bs ih =>
    simp only [totalM, maxM, List.length_cons]
    have h1 : b.m ≤ max b.m (maxM bs) := by omega
    have h2 : maxM bs ≤ max b.m (maxM bs) := by omega
    have h3 : (bs.length : Int) * maxM bs ≤ (bs.length : Int) * max b.m (maxM bs) := by
      have := Int.mul_nonneg (by omega : (0 : Int) ≤ bs.length) (by omega : 0 ≤ max b.m (maxM bs) - maxM bs)
      grind
    grind

theorem L_maxM_le_maxY (bs : List Branch) (hne : bs ≠ []) :
    L (maxM bs) ≤ maxY bs := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [maxM, maxY, Branch.y]
      have ht := b.ht
      have hm := b.hm
      have hL := b.L_ge_2
      have h1 : max b.m 0 = b.m := by omega
      have h2 : max (b.t + L b.m) 0 = b.t + L b.m := by omega
      rw [h1, h2]
      omega
    | cons c cs =>
      have ih' := ih (by simp)
      change L (max b.m (maxM (c :: cs))) ≤ max b.y (maxY (c :: cs))
      by_cases h : b.m ≥ maxM (c :: cs)
      · have heq : max b.m (maxM (c :: cs)) = b.m := by omega
        rw [heq]
        have : L b.m ≤ b.y := by unfold Branch.y; have := b.ht; omega
        omega
      · have heq : max b.m (maxM (c :: cs)) = maxM (c :: cs) := by omega
        rw [heq]
        omega

/-- Bound (3): For every nonempty list of branches,
    prodY bs - 1 >= totalT bs + binom2 (totalM bs + 1). -/
theorem bound3_prodY (bs : List Branch) (hne : bs ≠ []) :
    prodY bs - 1 ≥ totalT bs + binom2 (totalM bs + 1) := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [prodY, totalT, totalM, Branch.y]
      have hL := two_mul_L b.m
      have hB := two_mul_binom2 (b.m + 0 + 1)
      grind
    | cons c cs =>
      have ih' := ih (by simp)
      change b.y * prodY (c :: cs) - 1 ≥ b.t + totalT (c :: cs) + binom2 (b.m + totalM (c :: cs) + 1)
      let t' := totalT (c :: cs)
      let m' := totalM (c :: cs)
      let P' := prodY (c :: cs)
      have ht' : t' ≥ 0 := totalT_nonneg (c :: cs)
      have hm' : m' ≥ 1 := by have := totalM_ge_len (c :: cs); simp at this; omega
      have hB_b := two_mul_binom2 (b.m + 1)
      have hB_m' := two_mul_binom2 (m' + 1)
      have hB_sum := two_mul_binom2 (b.m + m' + 1)
      have hLb := two_mul_L b.m
      have hA : b.y - 1 = b.t + binom2 (b.m + 1) := by unfold Branch.y; grind
      have hb_ge_m : binom2 (b.m + 1) ≥ b.m := by
        have := b.L_sub_1_ge_m; grind
      have hm'_ge : binom2 (m' + 1) ≥ m' := by
        have h1 := binom2_succ_sub_m m'
        have h2 : 0 ≤ m' * (m' - 1) := Int.mul_nonneg (by omega) (by omega)
        omega
      have hP'_ge_m' : P' - 1 ≥ m' := by grind
      have hmul1 : (b.y - 1) * (P' - 1) ≥ b.m * m' :=
        int_mul_le_mul (by have := b.ht; omega) hP'_ge_m' (by have := b.hm; omega) (by omega)
      have hB_add : binom2 (b.m + m' + 1) = binom2 (b.m + 1) + binom2 (m' + 1) + b.m * m' := by
        grind
      have hexp : b.y * P' - 1 = (b.y - 1) + (P' - 1) + (b.y - 1) * (P' - 1) := by grind
      grind

/-- Bound (4): For every nonempty list of q >= 1 branches,
    prodY bs >= 2^(q - 1) * (sumA bs + 2 - q). -/
theorem bound4_prodY_pow2 (bs : List Branch) (hne : bs ≠ []) :
    prodY bs ≥ ((2 : Int) ^ (bs.length - 1)) * (sumA bs + 2 - (bs.length : Int)) := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [prodY, sumA, List.length_cons, List.length_nil]
      omega
    | cons c cs =>
      have ih' := ih (by simp)
      change b.y * prodY (c :: cs) ≥
        ((2 : Int) ^ ((c :: cs).length + 1 - 1)) * (b.y - 1 + sumA (c :: cs) + 2 - ((c :: cs).length + 1 : Int))
      have hpow : (2 : Int) ^ ((c :: cs).length + 1 - 1) = 2 * (2 : Int) ^ ((c :: cs).length - 1) := by
        have heq : (c :: cs).length + 1 - 1 = ((c :: cs).length - 1) + 1 := by simp
        rw [heq, Int.pow_succ]; grind
      rw [hpow]
      let q' := ((c :: cs).length : Int)
      let P' := prodY (c :: cs)
      let A' := sumA (c :: cs)
      let pow2 := (2 : Int) ^ ((c :: cs).length - 1)
      have hpow_pos : pow2 ≥ 1 := pow2_pos _
      have hy_ge2 : b.y ≥ 2 := b.y_ge_2
      have hP'_ge2 : P' ≥ 2 * pow2 := by
        have hA' : A' ≥ q' := by
          have h1 := sumA_ge_T_plus_M (c :: cs)
          have h2 := totalT_nonneg (c :: cs)
          have h3 := totalM_ge_len (c :: cs)
          omega
        have hmul := Int.mul_nonneg (by omega : 0 ≤ pow2) (by omega : 0 ≤ A' + 2 - q' - 2)
        grind
      have h1 : 2 * P' ≥ 2 * pow2 * (A' + 2 - q') := by grind
      have h2 : (b.y - 2) * P' ≥ (b.y - 2) * (2 * pow2) := by
        have := Int.mul_nonneg (by omega : 0 ≤ b.y - 2) (by omega : 0 ≤ P' - 2 * pow2)
        grind
      grind

/-- Corollary of Bound (4): prodY bs >= 2^(q - 1) * (totalT bs + totalM bs + 2 - q). -/
theorem bound4_prodY_TM (bs : List Branch) (hne : bs ≠ []) :
    prodY bs ≥ ((2 : Int) ^ (bs.length - 1)) * (totalT bs + totalM bs + 2 - (bs.length : Int)) := by
  have h4 := bound4_prodY_pow2 bs hne
  have hA := sumA_ge_T_plus_M bs
  have hpow_pos : (2 : Int) ^ (bs.length - 1) ≥ 1 := pow2_pos _
  have := Int.mul_nonneg (by omega : 0 ≤ (2 : Int) ^ (bs.length - 1))
    (by omega : 0 ≤ (sumA bs + 2 - bs.length) - (totalT bs + totalM bs + 2 - bs.length))
  grind

/-- Helper: 8 * (2^(q - 1))^2 >= 9 * q^2 + 4 * 2^(q - 1) for all q >= 3. -/
theorem pow2_sq_ge_9_q_sq_strict (q : Nat) (hq : q ≥ 3) :
    8 * ((2 : Int) ^ (q - 1)) * ((2 : Int) ^ (q - 1)) ≥
      9 * (q : Int) * (q : Int) + 4 * ((2 : Int) ^ (q - 1)) := by
  induction q with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 2
    · subst hk; decide
    · have hk3 : k ≥ 3 := by omega
      have ih' := ih hk3
      have hpow : (2 : Int) ^ (k + 1 - 1) = 2 * (2 : Int) ^ (k - 1) := by
        have heq : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [heq, Int.pow_succ]; grind
      rw [hpow]
      have hkk : (27 : Int) * (k : Int) * (k : Int) ≥ 18 * (k : Int) + 9 := by
        have : 0 ≤ ((k : Int) - 3) * (27 * (k : Int) + 63) := Int.mul_nonneg (by omega) (by omega)
        grind
      have hp_pos : (2 : Int) ^ (k - 1) ≥ 1 := pow2_pos _
      grind

/-- Bound (5) in integer form: For any q >= 3, m >= 1, xs >= L(m_max) with q * m_max >= m,
    we have 2 * xs * 2^(q - 1) >= 3 * m + 1. -/
theorem bound5_amgm {q : Nat} {m m_max xs : Int}
    (hq : q ≥ 3) (hm : m ≥ 1) (hmm : (q : Int) * m_max ≥ m)
    (hxs : xs ≥ L m_max) :
    2 * xs * ((2 : Int) ^ (q - 1)) ≥ 3 * m + 1 := by
  let p := (2 : Int) ^ (q - 1)
  have hp : p ≥ 4 := pow2_ge_4 (by omega)
  have hL := two_mul_L m_max
  have hq2 : (q : Int) * (q : Int) ≥ 9 :=
    int_mul_le_mul (by omega : (3 : Int) ≤ q) (by omega : (3 : Int) ≤ q) (by omega) (by omega)
  have hm_max_nonneg : m_max ≥ 0 := by
    by_cases hneg : m_max ≥ 0
    · exact hneg
    · have := Int.mul_nonneg (by omega : (0 : Int) ≤ q) (by omega : 0 ≤ -m_max - 1)
      grind
  have hq2_m2 : (q : Int) * (q : Int) * (m_max * m_max) ≥ m * m := by
    have h1 := int_mul_le_mul hmm hmm (by omega) (by omega)
    grind
  have h2xs : 2 * xs ≥ m_max * m_max + 2 := by
    have : m_max * (m_max + 1) ≥ m_max * m_max := by grind
    omega
  have hmain : (q : Int) * (q : Int) * (2 * xs) ≥ m * m + 2 * ((q : Int) * (q : Int)) := by
    have := Int.mul_nonneg (by omega : 0 ≤ (q : Int) * (q : Int))
      (by omega : 0 ≤ 2 * xs - (m_max * m_max + 2))
    grind
  have hpow9_strict : 8 * p * p ≥ 9 * (q : Int) * (q : Int) + 4 * p :=
    pow2_sq_ge_9_q_sq_strict q hq
  have hsq : 0 ≤ (2 * p * m - 3 * ((q : Int) * (q : Int))) * (2 * p * m - 3 * ((q : Int) * (q : Int))) :=
    int_sq_nonneg _
  have h1 : 4 * p * (p * ((q : Int) * (q : Int) * (2 * xs))) ≥
      4 * p * (p * (m * m + 2 * ((q : Int) * (q : Int)))) := by
    have h4p2 : 0 ≤ 4 * p * p := Int.mul_nonneg (by omega) (by omega)
    have := Int.mul_nonneg h4p2
      (by omega : 0 ≤ (q : Int) * (q : Int) * (2 * xs) - (m * m + 2 * ((q : Int) * (q : Int))))
    grind
  have h2 : 4 * p * (p * (m * m + 2 * ((q : Int) * (q : Int)))) ≥
      4 * p * ((q : Int) * (q : Int)) * (3 * m + 1) := by
    have hq2_pos : 0 ≤ (q : Int) * (q : Int) := int_sq_nonneg q
    have h3 : (8 * p * p) * ((q : Int) * (q : Int)) ≥
        (9 * (q : Int) * (q : Int) + 4 * p) * ((q : Int) * (q : Int)) := by
      have := Int.mul_nonneg hq2_pos (by omega : 0 ≤ 8 * p * p - (9 * (q : Int) * (q : Int) + 4 * p))
      grind
    grind
  have h4pq2_pos : 4 * p * ((q : Int) * (q : Int)) > 0 := Int.mul_pos (by omega) (by omega)
  have hfinal : (4 * p * ((q : Int) * (q : Int))) * (2 * xs * p - (3 * m + 1)) ≥ 0 := by grind
  by_cases hge : 2 * xs * p ≥ 3 * m + 1
  · exact hge
  · have hneg : (4 * p * ((q : Int) * (q : Int))) * (3 * m + 1 - 2 * xs * p) > 0 :=
      Int.mul_pos h4pq2_pos (by omega)
    grind

/-! ## Theorem 4, Case 2: Steps 2a and 2b -/

/-- Step 2a: Monotonicity in x_s.
    B1 - (T + L(M)) >= 2 * r > 0 for all s >= 2, r >= 1, m >= 2, t >= 0, S1 >= 0,
    and P - 1 >= t + binom2(m + 1). -/
theorem step2a_monotone_xs
    {s r m t S1 P : Int}
    (hs : s ≥ 2) (hr : r ≥ 1) (hm : m ≥ 2) (ht : t ≥ 0) (hS1 : S1 ≥ 0)
    (hP : P - 1 ≥ t + binom2 (m + 1)) :
    let k := s + r
    let T := (s - 1) + t
    let M := r + m
    let B1 := binom2 k + 1 + (s - 2) * S1 + (r + 1) * (P - 1)
    B1 - (T + L M) ≥ 2 * r := by
  intro k T M B1
  have hBk := two_mul_binom2 k
  have hBm := two_mul_binom2 (m + 1)
  have hLM := two_mul_L M
  have hdiff_id :
      2 * (B1 - (T + L M)) =
      2 * r * (P - 1 - m + s - 1)
        + 2 * (P - 1 - t - binom2 (m + 1))
        + (s - 1) * (s - 2)
        + 2 * (s - 2) * S1 := by
    grind
  have hbm_sub : 2 * (binom2 (m + 1) - m) = m * (m - 1) := binom2_succ_sub_m m
  have hmm : m * (m - 1) ≥ 2 :=
    int_mul_le_mul hm (by omega : (1 : Int) ≤ m - 1) (by omega) (by omega)
  have h1 : P - 1 - m + s - 1 ≥ 2 := by omega
  have h2 : 2 * r * (P - 1 - m + s - 1) ≥ 4 * r := by
    have := Int.mul_nonneg (by omega : 0 ≤ 2 * r) (by omega : 0 ≤ (P - 1 - m + s - 1) - 2)
    grind
  have h3 : 0 ≤ (s - 1) * (s - 2) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ 2 * (s - 2) * S1 := Int.mul_nonneg (by omega) hS1
  omega

/-- Helper: 2^(q + 1) > q^2 + 2 for all q >= 3. -/
theorem pow2_gt_sq_plus_2 (q : Nat) (hq : q ≥ 3) :
    (2 : Int) ^ (q + 1) > (q : Int) * (q : Int) + 2 := by
  induction q with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 2
    · subst hk; decide
    · have hk3 : k ≥ 3 := by omega
      have ih' := ih hk3
      rw [Int.pow_succ]
      have hkk : (k : Int) * (k : Int) ≥ 2 * (k : Int) + 1 := by
        have : 0 ≤ ((k : Int) - 3) * ((k : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
        grind
      grind

/-- Helper identity for Step 2b: exact difference 2*(D r - D 1). -/
theorem step2b_diff_id (s r m t S1 P xs Wsum : Int) :
    let D := fun (rr : Int) =>
      let k := s + rr
      let T := (s - 1) + t
      let M := rr + m
      let B0 := (k * (k - 1) + 1) + (binom2 k + 1) * S1 + (rr + 1) * (P - 1 - S1) + Wsum
      let B1 := binom2 k + 1 + (s - 2) * S1 + (rr + 1) * (P - 1)
      let Nnew := (xs - 1) * (T + L M) + T + L M + (L M - 1) + binom2 T + T * L M
      (B0 + (xs - 1) * B1) - Nnew
    let T := (s - 1) + t
    let C1 := (s - 1) * (xs + 1) + (s - 2) * S1 + xs * (P - 1 - m) - m * (T + 1)
    2 * (D r - D 1) = (r - 1) * ((S1 - T) * (r + 2) + 2 * C1) := by
  intro D T C1
  have hBk_r := two_mul_binom2 (s + r)
  have hBk_1 := two_mul_binom2 (s + 1)
  have hLM_r := two_mul_L (r + m)
  have hLM_1 := two_mul_L (1 + m)
  -- Express binom2 and L differences cleanly so grind finishes in O(1) steps:
  have hdB : 2 * (binom2 (s + r) - binom2 (s + 1)) = (r - 1) * (2 * s + r) := by grind
  have hdL : 2 * (L (r + m) - L (1 + m)) = (r - 1) * (2 * m + r + 2) := by grind
  have hB0 : 2 * (((s + r) * (s + r - 1) + 1 + (binom2 (s + r) + 1) * S1 + (r + 1) * (P - 1 - S1) + Wsum)
      - ((s + 1) * (s + 1 - 1) + 1 + (binom2 (s + 1) + 1) * S1 + (1 + 1) * (P - 1 - S1) + Wsum)) =
      (r - 1) * (2 * (2 * s + r) + (2 * s + r) * S1 + 2 * (P - 1 - S1)) := by grind
  have hB1 : 2 * ((binom2 (s + r) + 1 + (s - 2) * S1 + (r + 1) * (P - 1))
      - (binom2 (s + 1) + 1 + (s - 2) * S1 + (1 + 1) * (P - 1))) =
      (r - 1) * ((2 * s + r) + 2 * (P - 1)) := by grind
  have hN : 2 * (((xs - 1) * (T + L (r + m)) + T + L (r + m) + (L (r + m) - 1) + binom2 T + T * L (r + m))
      - ((xs - 1) * (T + L (1 + m)) + T + L (1 + m) + (L (1 + m) - 1) + binom2 T + T * L (1 + m))) =
      (r - 1) * ((xs + 1 + T) * (2 * m + r + 2)) := by grind
  grind

/-- Step 2b: The quadratic D(r) = (B0 + (xs - 1)*B1) - N_new(r) satisfies
    D(r) >= D(1) for all r >= 1, because C2 >= 0 and C1 > 0. -/
theorem step2b_D_ge_D1
    {q : Nat} {s r m t S1 P xs Wsum m_max : Int}
    (hq : q ≥ 2) (hs2 : s ≥ 2) (hsq : s ≤ (q : Int) + 1) (hr : r ≥ 1)
    (hm : m ≥ (q : Int)) (ht : t ≥ 0)
    (hS1 : S1 ≥ t + (q : Int))
    (hP3 : P - 1 ≥ t + binom2 (m + 1))
    (hP4 : P ≥ ((2 : Int) ^ (q - 1)) * (t + m + 2 - (q : Int)))
    (hxs2 : xs ≥ 2)
    (hxs_q2 : q = 2 → xs ≥ m)
    (hmm : (q : Int) * m_max ≥ m)
    (hxs_L : xs ≥ L m_max) :
    let D := fun (rr : Int) =>
      let k := s + rr
      let T := (s - 1) + t
      let M := rr + m
      let B0 := (k * (k - 1) + 1) + (binom2 k + 1) * S1 + (rr + 1) * (P - 1 - S1) + Wsum
      let B1 := binom2 k + 1 + (s - 2) * S1 + (rr + 1) * (P - 1)
      let Nnew := (xs - 1) * (T + L M) + T + L M + (L M - 1) + binom2 T + T * L M
      (B0 + (xs - 1) * B1) - Nnew
    D r ≥ D 1 := by
  intro D
  let T := (s - 1) + t
  let C1 := (s - 1) * (xs + 1) + (s - 2) * S1 + xs * (P - 1 - m) - m * (T + 1)
  have hdiff_id : 2 * (D r - D 1) = (r - 1) * ((S1 - T) * (r + 2) + 2 * C1) :=
    step2b_diff_id s r m t S1 P xs Wsum
  have hS1_ge_T : S1 ≥ T := by omega
  have hbm_sub : 2 * (binom2 (m + 1) - m) = m * (m - 1) := binom2_succ_sub_m m
  have hC1_pos : C1 ≥ 1 := by
    by_cases hxm : xs ≥ m
    · -- Case 1: xs >= m
      by_cases hm2 : m = 2
      · have hP_m2 : P - 1 - m ≥ t + 1 := by
          have : m * (m - 1) = 2 := by rw [hm2]; decide
          omega
        have h1 : xs * (P - 1 - m) ≥ 2 * (t + 1) :=
          int_mul_le_mul hxs2 hP_m2 (by omega) (by omega)
        have h2 : (s - 1) * (xs + 1) ≥ (s - 1) * 3 :=
          int_mul_le_mul (by omega : s - 1 ≤ s - 1) (by omega : (3 : Int) ≤ xs + 1) (by omega) (by omega)
        have h3 : 0 ≤ (s - 2) * S1 := Int.mul_nonneg (by omega) (by omega)
        grind
      · have hm3 : m ≥ 3 := by omega
        have hmm2 : m * (m - 1) ≥ 2 * m := by
          have := Int.mul_nonneg (by omega : 0 ≤ m) (by omega : 0 ≤ m - 3)
          grind
        have hP_m : P - 1 - m ≥ T := by omega
        have h1 : xs * (P - 1 - m) ≥ m * T :=
          int_mul_le_mul hxm hP_m (by omega) (by omega)
        have h2 : (s - 1) * (xs + 1) ≥ 1 * (m + 1) :=
          int_mul_le_mul (by omega : (1 : Int) ≤ s - 1) (by omega : m + 1 ≤ xs + 1) (by omega) (by omega)
        have h3 : 0 ≤ (s - 2) * S1 := Int.mul_nonneg (by omega) (by omega)
        grind
    · -- Case 2: xs < m => q >= 3
      have hq3 : q ≥ 3 := by
        by_cases hq2 : q = 2
        · have := hxs_q2 hq2; omega
        · omega
      let p := (2 : Int) ^ (q - 1)
      have hp_ge4 : p ≥ 4 := pow2_ge_4 (by omega)
      have hamgm : 2 * xs * p ≥ 3 * m + 1 := bound5_amgm hq3 (by omega) hmm hxs_L
      have h4p : (2 : Int) ^ (q + 1) = 4 * p := by
        have : q + 1 = (q - 1) + 2 := by omega
        rw [this, Int.pow_succ, Int.pow_succ]; grind
      have h2q := pow2_gt_sq_plus_2 q hq3
      have hconst_pos : p * (m - (q : Int) + 2) - 1 - m ≥ 0 := by
        have hq_sq : (q : Int) * (q : Int) ≥ 3 * (q : Int) := by
          have := Int.mul_nonneg (by omega : (0 : Int) ≤ q) (by omega : (0 : Int) ≤ q - 3)
          grind
        have h2p_gt_q : 2 * p > (q : Int) + 1 := by omega
        have hpm : (p - 1) * m ≥ (p - 1) * (q : Int) := by
          have := Int.mul_nonneg (by omega : 0 ≤ p - 1) (by omega : 0 ≤ m - (q : Int))
          grind
        grind
      have hxs_P : xs * (P - 1 - m) ≥ xs * (p * t) + 2 * (p * (m - (q : Int) + 2) - 1 - m) := by
        have h1 : xs * (P - 1 - m) ≥ xs * (p * t + (p * (m - (q : Int) + 2) - 1 - m)) := by
          have hP_split : 0 ≤ (P - 1 - m) - (p * t + (p * (m - (q : Int) + 2) - 1 - m)) := by grind
          have := Int.mul_nonneg (by omega : 0 ≤ xs) hP_split
          grind
        have h2 : xs * (p * (m - (q : Int) + 2) - 1 - m) ≥ 2 * (p * (m - (q : Int) + 2) - 1 - m) := by
          have := Int.mul_nonneg (by omega : 0 ≤ xs - 2) hconst_pos
          grind
        grind
      have ht_part : xs * (p * t) ≥ m * t := by
        have h1 : 2 * (xs * (p * t)) = (2 * xs * p) * t := by grind
        have h2 : (2 * xs * p) * t ≥ (3 * m + 1) * t := by
          have := Int.mul_nonneg (by omega : 0 ≤ 2 * xs * p - (3 * m + 1)) ht
          grind
        have h3 : (3 * m + 1) * t ≥ 2 * (m * t) := by
          have := Int.mul_nonneg (by omega : 0 ≤ m + 1) ht
          grind
        omega
      have hf_pos : 2 * (p * (m - (q : Int) + 2) - 1 - m) + 3 * (s - 1) - m * s ≥ 1 := by
        have hslope : 2 * p - 2 - s ≥ 2 := by
          by_cases hq3eq : q = 3
          · subst hq3eq; omega
          · have hq4 : q ≥ 4 := by omega
            have hq_sq : (q : Int) * (q : Int) ≥ 2 * (q : Int) + 8 := by
              have := Int.mul_nonneg (by omega : (0 : Int) ≤ q - 4) (by omega : (0 : Int) ≤ q + 2)
              grind
            omega
        have hmono : (2 * p - 2 - s) * m ≥ (2 * p - 2 - s) * (q : Int) := by
          have := Int.mul_nonneg (by omega : 0 ≤ 2 * p - 2 - s) (by omega : 0 ≤ m - (q : Int))
          grind
        have hfq_ge : 4 * p - 2 * (q : Int) - 5 - ((q : Int) - 3) * s ≥ 4 * p - (q : Int) * (q : Int) - 2 := by
          have := Int.mul_nonneg (by omega : (0 : Int) ≤ q - 3) (by omega : 0 ≤ (q : Int) + 1 - s)
          grind
        grind
      have h3s : (s - 1) * (xs + 1) ≥ (s - 1) * 3 :=
        int_mul_le_mul (by omega : s - 1 ≤ s - 1) (by omega : (3 : Int) ≤ xs + 1) (by omega) (by omega)
      have hs2S1 : 0 ≤ (s - 2) * S1 := Int.mul_nonneg (by omega) (by omega)
      grind
  have h1 : 0 ≤ (S1 - T) * (r + 2) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (r - 1) * ((S1 - T) * (r + 2) + 2 * C1) := Int.mul_nonneg (by omega) (by omega)
  omega

end ChainConjecture
