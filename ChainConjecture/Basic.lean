/-
  ChainConjecture/Basic.lean

  Core definitions (L, W, binom2) and pure Lean 4 formalizations of:
  - Lemma 2 (End-attachments at a cut vertex & c = 1 uniqueness for n >= 6)
  - Lemma 3 (Branch-Sliding along two bridges)
-/

namespace ChainConjecture

/-! ## Elementary nonlinear Int helpers -/

theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb

theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have := Int.mul_nonneg h' h'
    grind

theorem int_mul_le_mul {a b c d : Int} (hab : a ≤ b) (hcd : c ≤ d)
    (ha : 0 ≤ a) (hc : 0 ≤ c) : a * c ≤ b * d := by
  have h1 : 0 ≤ (b - a) * c := Int.mul_nonneg (by omega) hc
  have h2 : 0 ≤ b * (d - c) := Int.mul_nonneg (by omega) (by omega)
  grind

/-! ## Core graph-invariant functions -/

/-- Triangular number C(k, 2) = k*(k-1)/2 in Int. -/
def binom2 (k : Int) : Int := k * (k - 1) / 2

/-- Number of connected induced subgraphs containing the root vertex v
    for an optimal end-attachment of m >= 1 non-cut vertices:
    L(m) = m*(m+1)/2 + 1. -/
def L (m : Int) : Int := m * (m + 1) / 2 + 1

/-- Number of nonempty connected induced subgraphs NOT containing v
    for an optimal end-attachment of m >= 1 non-cut vertices:
    W(1) = 1, W(2) = 2, W(m) = m*(m+1)/2 for m >= 3. -/
def W (m : Int) : Int :=
  if m = 1 then 1
  else if m = 2 then 2
  else m * (m + 1) / 2

theorem even_mul_succ (k : Int) : 2 ∣ k * (k + 1) := by
  have h : k = 2 * (k / 2) ∨ k + 1 = 2 * ((k + 1) / 2) := by omega
  rcases h with h0 | h1
  · refine ⟨(k / 2) * (k + 1), ?_⟩; rw [h0]; grind
  · refine ⟨k * ((k + 1) / 2), ?_⟩; rw [h1]; grind

theorem two_mul_binom2 (k : Int) : 2 * binom2 k = k * (k - 1) := by
  unfold binom2
  have ⟨q, hq⟩ := even_mul_succ (k - 1)
  have h : k * (k - 1) = 2 * q := by grind
  omega

theorem two_mul_L (m : Int) : 2 * L m = m * (m + 1) + 2 := by
  unfold L
  have ⟨q, hq⟩ := even_mul_succ m
  omega

theorem two_mul_W_ge3 {m : Int} (hm : m ≥ 3) : 2 * W m = m * (m + 1) := by
  unfold W
  have h1 : m ≠ 1 := by omega
  have h2 : m ≠ 2 := by omega
  simp [h1, h2]
  have ⟨q, hq⟩ := even_mul_succ m
  omega

theorem delta_L_eq (m r : Int) :
    2 * (L (m + r) - L m) = 2 * r * m + r * (r + 1) := by
  have h1 := two_mul_L (m + r)
  have h2 := two_mul_L m
  grind

theorem delta_W_le_delta_L_m1 {r : Int} (hr : r ≥ 1) :
    W (1 + r) - W 1 ≤ L (1 + r) - L 1 := by
  have hL1 : L 1 = 2 := by decide
  have hW1 : W 1 = 1 := by decide
  by_cases hr1 : r = 1
  · subst hr1; decide
  · have hm : 1 + r ≥ 3 := by omega
    have hW := two_mul_W_ge3 hm
    have hL := two_mul_L (1 + r)
    omega

theorem delta_W_le_delta_L_plus_1 {m r : Int} (hm : m ≥ 1) (hr : r ≥ 1) :
    W (m + r) - W m ≤ L (m + r) - L m + 1 := by
  by_cases hm1 : m = 1
  · subst hm1; have := delta_W_le_delta_L_m1 hr; omega
  · by_cases hm2 : m = 2
    · subst hm2
      have hW2 : W 2 = 2 := by decide
      have hL2 : L 2 = 4 := by decide
      have hmr : 2 + r ≥ 3 := by omega
      have hW := two_mul_W_ge3 hmr
      have hL := two_mul_L (2 + r)
      omega
    · have hm3 : m ≥ 3 := by omega
      have hmr : m + r ≥ 3 := by omega
      have hW1 := two_mul_W_ge3 hm3
      have hW2 := two_mul_W_ge3 hmr
      have hL1 := two_mul_L m
      have hL2 := two_mul_L (m + r)
      omega

/-! ## Lemma 2: End-Attachments at a Cut Vertex -/

/-- Lemma 2(2): For m = 3 and X >= 4, C_4 strictly beats 3 pendant edges. -/
theorem lemma2_m3 {X : Int} (hX : X ≥ 4) :
    6 + 6 * X < 3 + 7 * X := by omega

/-- Lemma 2(2): Merging a pendant (a = 1) and a cycle C_{b+1} (b >= 3) into C_{b+2}
    strictly decreases Phi_X for every X >= 2. -/
theorem lemma2_merge_1_b {X b : Int} (hX : X ≥ 2) (hb : b ≥ 3) :
    X * (L 1 * L b - L (1 + b)) > W (1 + b) - W 1 - W b := by
  have hL1 : L 1 = 2 := by decide
  have hW1 : W 1 = 1 := by decide
  have hLb := two_mul_L b
  have hL1b := two_mul_L (1 + b)
  have hWb := two_mul_W_ge3 hb
  have hW1b := two_mul_W_ge3 (by omega : 1 + b ≥ 3)
  have hdiffN : 2 * (L 1 * L b - L (1 + b)) = b * (b - 1) := by grind
  have hdiffW : W (1 + b) - W 1 - W b = b := by grind
  have h1 : 0 ≤ (b - 3) * b := Int.mul_nonneg (by omega) (by omega)
  have h2 : L 1 * L b - L (1 + b) ≥ b := by grind
  have h3 : 0 ≤ (X - 2) * (L 1 * L b - L (1 + b)) := Int.mul_nonneg (by omega) (by omega)
  grind

/-- Lemma 2(2): Merging two cycles C_{a+1}, C_{b+1} (a, b >= 3) into C_{a+b+1}
    strictly decreases Phi_X for every X >= 2. -/
theorem lemma2_merge_a_b {X a b : Int} (hX : X ≥ 2) (ha : a ≥ 3) (hb : b ≥ 3) :
    X * (L a * L b - L (a + b)) > W (a + b) - W a - W b := by
  have hLa := two_mul_L a
  have hLb := two_mul_L b
  have hLab := two_mul_L (a + b)
  have hWa := two_mul_W_ge3 ha
  have hWb := two_mul_W_ge3 hb
  have hWab := two_mul_W_ge3 (by omega : a + b ≥ 3)
  have hdiffW : W (a + b) - W a - W b = a * b := by grind
  have hdiffN : 4 * (L a * L b - L (a + b)) = a * b * ((a + 1) * (b + 1) - 4) := by grind
  have hfac : 12 ≤ (a + 1) * (b + 1) - 4 := by
    have := int_mul_le_mul (by omega : (4 : Int) ≤ a + 1) (by omega : (4 : Int) ≤ b + 1) (by omega) (by omega)
    omega
  have hab : 9 ≤ a * b := int_mul_le_mul ha hb (by omega) (by omega)
  have hprod : 12 * (a * b) ≤ a * b * ((a + 1) * (b + 1) - 4) := by
    have := Int.mul_nonneg (by omega : 0 ≤ a * b) (by omega : 0 ≤ ((a + 1) * (b + 1) - 4) - 12)
    grind
  have hN : 3 * (a * b) ≤ L a * L b - L (a + b) := by omega
  have hXprod : 2 * (L a * L b - L (a + b)) ≤ X * (L a * L b - L (a + b)) := by
    have := Int.mul_nonneg (by omega : 0 ≤ X - 2) (by omega : 0 ≤ L a * L b - L (a + b))
    grind
  omega

/-- Lemma 2(2): Merging 4 pendant edges into C_5 strictly decreases Phi_X for every X >= 2. -/
theorem lemma2_merge_4_pendants {X : Int} (hX : X ≥ 2) :
    X * (16 - L 4) > W 4 - 4 := by
  have hL4 : L 4 = 11 := by decide
  have hW4 : W 4 = 10 := by decide
  rw [hL4, hW4]
  omega

/-- Lemma 2(3): For c = 1 and n >= 6, among two-block graphs with sizes (a, b) where a, b >= 3,
    the tadpole (1, a + b - 1) strictly beats (a, b).
    Uses the exact degree-4 polynomial identity in x = a - 3, y = b - 3 >= 0. -/
theorem lemma2_c1_two_cycles {a b : Int} (ha : a ≥ 3) (hb : b ≥ 3) :
    L a * L b + W a + W b > 2 * L (a + b - 1) + 1 + W (a + b - 1) := by
  have hLa := two_mul_L a
  have hLb := two_mul_L b
  have hLab := two_mul_L (a + b - 1)
  have hWa := two_mul_W_ge3 ha
  have hWb := two_mul_W_ge3 hb
  have hWab := two_mul_W_ge3 (by omega : a + b - 1 ≥ 3)
  let x := a - 3
  let y := b - 3
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have hid :
      4 * (L a * L b + W a + W b - (2 * L (a + b - 1) + 1 + W (a + b - 1))) =
      52 + 46 * (x + y) + 10 * (x * x + y * y) + 37 * (x * y)
        + 7 * ((x * y) * (x + y)) + (x * y) * (x * y) := by
    grind
  have h1 : 0 ≤ x * x := int_sq_nonneg x
  have h2 : 0 ≤ y * y := int_sq_nonneg y
  have h3 : 0 ≤ x * y := Int.mul_nonneg hx hy
  have h4 : 0 ≤ (x * y) * (x + y) := Int.mul_nonneg h3 (by omega)
  have h5 : 0 ≤ (x * y) * (x * y) := int_sq_nonneg (x * y)
  omega

/-! ## Lemma 3: Branch-Sliding Along Two Bridges -/

/-- Exact bridge identity from Lemma 3:
    For any connected graph H with two bridges uv, vw sharing v,
    and component counts a = N_u(A) >= 1, m = N_v(M) >= 1, c0 = N_w(C) >= 1,
    we have (N_v(H) - N_u(H)) + (N_v(H) - N_w(H)) = (m - 1)*(a + c0) + 2*m >= 2. -/
theorem lemma3_bridge_identity (a m c0 : Int) :
    (m * (1 + a) * (1 + c0) - a * (1 + m * (1 + c0))) +
    (m * (1 + a) * (1 + c0) - c0 * (1 + m * (1 + a))) =
    (m - 1) * (a + c0) + 2 * m := by
  grind

/-- Lemma 3 strict inequality: N_v(H) > min(N_u(H), N_w(H)). -/
theorem lemma3_branch_sliding {a m c0 : Int} (ha : a ≥ 1) (hm : m ≥ 1) (hc0 : c0 ≥ 1) :
    m * (1 + a) * (1 + c0) > min (a * (1 + m * (1 + c0))) (c0 * (1 + m * (1 + a))) := by
  have hid := lemma3_bridge_identity a m c0
  have h1 : 0 ≤ (m - 1) * (a + c0) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- Gluing difference identity: detaching F from v and reattaching at u changes N(G) by
    (N_v(F) - 1) * (N_v(H) - N_u(H)) > 0 whenever N_v(F) >= 2 and N_v(H) > N_u(H). -/
theorem lemma3_reattach_strict {NF_v NH_v NH_u : Int}
    (hF : NF_v ≥ 2) (hH : NH_v > NH_u) :
    (NF_v - 1) * (NH_v - NH_u) > 0 :=
  Int.mul_pos (by omega) (by omega)

end ChainConjecture
