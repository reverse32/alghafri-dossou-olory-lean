"""
Standalone reproducible verification of the finite bounded region
2 <= q <= 6, s >= 3, 4*x_s < 3*m + 17 (m <= 48, x_s <= 40)
in Step 2c of Theorem 4 of proof.md.
"""

def L(m):
    return m * (m + 1) // 2 + 1

def verify_finite_region():
    # For each q in 2..6 and each x_s in 2..40, enumerate all reachable (m, t, min_P, min_S1)
    # from q branches with y_j = t_j + L(m_j) <= x_s, at least one equal to x_s,
    # and 4*x_s < 3*m + 17 (so m <= 48).
    # Notice Delta = Delta_LHS - Delta_RHS is strictly INCREASING in P and S1 (since ds >= 0),
    # so for each (q, x_s, m, t) it suffices to track ONLY the minimum possible P and minimum S1!
    # Wait: S1 = sum(y_j - 1) >= t + m is even smaller if we minimize P and S1 independently (conservative!).
    min_delta = 10**18
    min_witness = None
    total_states = 0

    for xs in range(2, 41):
        # Single-branch options (m_j, t_j, y_j) with y_j <= xs
        opts = []
        for mj in range(1, 15):
            lm = L(mj)
            if lm > xs:
                break
            for tj in range(0, xs - lm + 1):
                opts.append((mj, tj, tj + lm))

        # DP: state[q_cur][(m, t, has_xs)] = (min_P, min_S1)
        dp = {(0, 0, False): (1, 0)}
        for q_cur in range(1, 7):
            new_dp = {}
            for (m, t, has_xs), (min_P, min_S1) in dp.items():
                for mj, tj, yj in opts:
                    nm = m + mj
                    if nm > 48:
                        continue
                    nt = t + tj
                    nh = has_xs or (yj == xs)
                    nP = min_P * yj
                    nS1 = min_S1 + (yj - 1)
                    key = (nm, nt, nh)
                    if key not in new_dp:
                        new_dp[key] = (nP, nS1)
                    else:
                        old_P, old_S1 = new_dp[key]
                        new_dp[key] = (min(old_P, nP), min(old_S1, nS1))
            dp = new_dp

            if q_cur >= 2:
                for (m, t, has_xs), (P, S1) in dp.items():
                    if not has_xs:
                        continue
                    if not (4 * xs < 3 * m + 17):
                        continue
                    total_states += 1
                    for s in range(3, q_cur + 2):
                        T = (s - 1) + t
                        for mn, tn, yn in opts:
                            a_p = yn - 1
                            dL = mn * (m + 1) + mn * (mn + 1) // 2
                            for ds in (0, 1):
                                dT = tn + ds
                                s_new = s + ds
                                dLHS = (2 * xs * P + s_new * (s_new + 1) // 2 - 1) * a_p
                                if ds == 1:
                                    dLHS += 2 * (s + 1) + (s + 1) * (S1 + xs - 1)
                                dRHS = (xs + T + 1) * dL + dT * (L(m + mn + 1) + xs + T) + dT * (dT - 1) // 2
                                delta = dLHS - dRHS
                                if delta < min_delta:
                                    min_delta = delta
                                    min_witness = (q_cur, s, xs, m, t, P, S1, mn, tn, ds, delta)
                                assert delta >= 1, f"FAILED! {(q_cur, s, xs, m, t, P, S1, mn, tn, ds, delta)}"

    print(f"Exhaustively verified {total_states} reachable (q, x_s, m, t) states in 2 <= q <= 6, 4*x_s < 3*m + 17.")
    print(f"Minimum Delta = {min_delta} >= 1.")
    print(f"Witness (q, s, x_s, m, t, P, S1, m', t', ds, Delta) = {min_witness}")

if __name__ == "__main__":
    verify_finite_region()
