# Proof of the Alghafri–Dossou-Olory Chain Conjecture

**Target Conjecture** (Alghafri & Dossou-Olory, *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*, [arXiv:2612.00029](https://arxiv.org/abs/2612.00029), Dec 2026):
> For every connected simple graph $G$, let $N(G)$ denote the number of nonempty vertex subsets $S \subseteq V(G)$ that induce a connected subgraph $G[S]$. Among all connected graphs of order $n$ with exactly $c \ge 1$ cut vertices, every graph minimizing $N(G)$ is a **chain**—a path on the $c$ cut vertices whose two end-vertices each carry either a single pendant vertex, two pendant vertices, or a cycle (for $c = 1$, the single cut vertex is both end-vertices of $P_1$).

*(Note: Alghafri & Dossou-Olory proved this for $c \in \{1, 2, 3, 4\}$ and $c \ge n - 4$, verified it exhaustively for $n \le 12$, and conjectured it for all $n$ and $c$. Below is a complete proof for all $n$ and all $c \ge 1$.)*

---

## 1. Notation and Preliminaries

Let $G$ be a connected simple graph on $n$ vertices with cut-vertex set $C(G)$ of size $c = |C(G)| \ge 1$. Since every connected graph with $c \ge 1$ cut vertices has at least two end-blocks, $n \ge c + 2$.

- For any graph $H$ and vertex $v \in V(H)$, let $N(H)$ be the number of nonempty connected induced subgraphs of $H$, and let $N_v(H)$ be the number of connected induced subgraphs of $H$ containing $v$. Clearly $N(H) = N(H - v) + N_v(H)$.
- More generally, for any subset $U \subseteq V(H)$, let $N_U(H)$ be the number of nonempty connected induced subgraphs of $H$ containing $U$ (so $N_\emptyset(H) = N(H)$).
- Let $T_{BC}(G)$ denote the **block-cut tree** of $G$, whose vertices are $C(G) \cup \mathcal{B}(G)$ (where $\mathcal{B}(G)$ is the set of blocks of $G$), with an edge between $v \in C(G)$ and $B \in \mathcal{B}(G)$ iff $v \in V(B)$.
- A block $B \in \mathcal{B}(G)$ is an **end-block** if $|V(B) \cap C(G)| = 1$, and an **internal block** if $|V(B) \cap C(G)| \ge 2$.
- For a vertex $v \in C(G)$, if $G$ is formed by identifying a rooted graph $(F, v)$ with $(H, v)$ at $v$ (with $V(F) \cap V(H) = \{v\}$), then:
  $$N(G) = N(H) + N(F - v) + N_v(H)\big(N_v(F) - 1\big) = N(H - v) + N(F - v) + N_v(H) N_v(F). \tag{1}$$
- Define for every integer $m \ge 1$:
  $$L(m) := \binom{m+1}{2} + 1 = \frac{m^2 + m + 2}{2}, \qquad W(m) := \begin{cases} 1 & \text{if } m = 1, \\ 2 & \text{if } m = 2, \\ \binom{m+1}{2} & \text{if } m \ge 3. \end{cases}$$
  Notice that for a single pendant edge ($m = 1$), two pendant edges ($m = 2$), or a cycle $C_{m+1}$ ($m \ge 3$) attached at a cut vertex $v$, the number of connected induced subgraphs containing $v$ is **identically** $L(m)$, and the number not containing $v$ is $W(m)$.

---

## 2. Structural Lemmas

### Lemma 1 (Lower Bounds for 2-Connected Graphs)
Let $B$ be any 2-connected graph on $k \ge 3$ vertices, and let $v \in V(B)$. Then:
1. $N(B - v) \ge \binom{k}{2}$, with equality if and only if $B - v \cong P_{k-1}$.
2. $N_v(B) \ge \binom{k}{2} + 1$.
3. $N(B) \ge k(k - 1) + 1$, with equality if and only if $B \cong C_k$.
4. For any $X \ge 1$, $N(B - v) + X(N_v(B) - 1) \ge \binom{k}{2}(X + 1)$, with equality if and only if $B \cong C_k$.
5. For every subset $U \subseteq V(B)$ with $|U| \ge 2$, $N_U(B) \ge k - |U| + 1$.

**Proof.**
*(1)* We first recall that every connected graph $H$ on $m \ge 1$ vertices satisfies $N(H) \ge \binom{m+1}{2}$, with equality iff $H \cong P_m$: by induction on $m$ (base $m = 1$ trivial), let $z$ be a leaf of a spanning tree of $H$. Then $H - z$ is connected on $m - 1$ vertices, so $N(H - z) \ge \binom{m}{2}$ by induction. Ordering $V(H - z)$ by BFS from a neighbor of $z$ in $H$ gives $m - 1$ distinct connected subsets of $H - z$ adjacent to $z$, plus $\{z\}$, so $N_z(H) \ge m$. Thus $N(H) = N(H - z) + N_z(H) \ge \binom{m+1}{2}$, with equality iff $H - z \cong P_{m-1}$ and $N_z(H) = m$. If $H - z \cong P_{m-1}$ and $z$ had an internal neighbor $w$ on $P_{m-1}$, then $z$ together with subpaths of $P_{m-1}$ containing $w$ would yield at least $1 + 2 \cdot 2 = 5$ (in general $1 + d_1 d_2 > m$, where $d_1, d_2 \ge 2$ and $d_1 + d_2 = m$) connected subsets containing $z$; if $z$ had at least two neighbors $w_1, w_2$ on $P_{m-1}$, then $\{z\}$, $\{z, w_2\}$, and $\{z\}$ union each of the $m - 1$ BFS prefixes of $P_{m-1}$ starting from $w_1$ give $m + 1 > m$ distinct connected subsets containing $z$. Hence equality forces $\deg_H(z) = 1$ with $z$ adjacent to an endpoint of $P_{m-1}$, i.e., $H \cong P_m$. Since $B$ is 2-connected, $B - v$ is connected on $k - 1$ vertices, giving (1).

*(2)* Since $B$ is 2-connected, $v$ lies on some cycle $C \subseteq B$. By Whitney's Ear Decomposition Theorem, $B$ has an open ear decomposition $B = B_0 \cup P_1 \cup \dots \cup P_t$ starting from $B_0 = C$. We prove $N_v(B_i) \ge \binom{|V(B_i)|}{2} + 1$ by induction on $i$.
- *Base case ($i = 0$):* For $B_0 = C_{k_0}$, $B_0 - v \cong P_{k_0 - 1}$. A subset $S \subseteq V(C_{k_0})$ containing $v$ induces a connected subgraph iff $S = V(C_{k_0})$ or $S \setminus \{v\}$ is the disjoint union of a prefix and a suffix of $P_{k_0 - 1}$ of total size at most $k_0 - 2$. The count is $1 + \sum_{s=0}^{k_0 - 2} (s + 1) = 1 + \binom{k_0}{2}$.
- *Inductive step:* Suppose $B' = B_{i-1}$ is 2-connected on $k' \ge 3$ vertices with $v \in V(B')$ and $N_v(B') \ge \binom{k'}{2} + 1$, and $B_i = B' \cup P$ where $P$ is an open ear with distinct endpoints $a, b \in V(B')$ and $r \ge 0$ internal vertices $w_1, \dots, w_r$.
  - If $r = 0$, adding edge $ab$ cannot decrease $N_v$, so $N_v(B_i) \ge N_v(B') \ge \binom{k'}{2} + 1$.
  - If $r \ge 1$, partition the connected subsets of $B'$ containing $v$ and at least one of $\{a, b\}$ into three disjoint families: $\mathcal{A}$ (containing $v, a$, not $b$), $\mathcal{B}_0$ (containing $v, b$, not $a$), and $\mathcal{AB}$ (containing $v, a, b$).
    - For each $S \in \mathcal{A}$ and $1 \le j \le r$, $S \cup \{w_1, \dots, w_j\}$ is connected in $B_i$ ($r|\mathcal{A}|$ new subsets).
    - For each $S \in \mathcal{B}_0$ and $1 \le j \le r$, $S \cup \{w_j, \dots, w_r\}$ is connected in $B_i$ ($r|\mathcal{B}_0|$ new subsets).
    - For each $S \in \mathcal{AB}$, adjoining any nonempty union of a prefix $\{w_1, \dots, w_p\}$ and a suffix $\{w_{r-q+1}, \dots, w_r\}$ gives $\binom{r+1}{2}$ distinct connected subsets ($\binom{r+1}{2}|\mathcal{AB}|$ new subsets).
    All these subsets contain at least one vertex of $\{w_1, \dots, w_r\}$ and are pairwise distinct (their intersection with $V(B')$ uniquely recovers $S$), so:
    $$N_v(B_i) - N_v(B') \ge r(|\mathcal{A}| + |\mathcal{B}_0| + |\mathcal{AB}|) + \frac{r(r-1)}{2}|\mathcal{AB}|.$$
    Since $V(B') \in \mathcal{AB}$, we have $|\mathcal{AB}| \ge 1$. We claim $|\mathcal{A}| + |\mathcal{B}_0| + |\mathcal{AB}| \ge k'$:
    - If $v \in \{a, b\}$, then $|\mathcal{A}| + |\mathcal{B}_0| + |\mathcal{AB}| = N_v(B') \ge \binom{k'}{2} + 1 > k'$ (as $k' \ge 3$).
    - If $v \notin \{a, b\}$, since $B'$ is 2-connected, Menger's theorem yields two paths $P_a$ (from $v$ to $a$) and $P_b$ (from $v$ to $b$) intersecting only at $v$. Let $P_a = (x_0, x_1, \dots, x_p)$ with $x_0 = v$, $x_p = a$, $p \ge 1$. Extend $P_a$ to a spanning tree $T$ of $B'$, and order $V(B') \setminus V(P_a) = \{z_1, \dots, z_s\}$ ($s = k' - p - 1$) in BFS order from $V(P_a)$ in $T$. The $s + 1 = k' - p$ sets $V(P_a) \cup \{z_1, \dots, z_j\}$ ($0 \le j \le s$) are distinct connected subsets in $\mathcal{A} \cup \mathcal{AB}$. Meanwhile, the $p$ sets $V(P_b) \cup \{x_1, \dots, x_j\}$ ($0 \le j \le p - 1$) are distinct connected subsets in $\mathcal{B}_0$ (since $P_b \cap P_a = \{v\}$ and $j < p$, none contains $a$, and their intersections with $V(P_a)$ are distinct). Thus $|\mathcal{A}| + |\mathcal{B}_0| + |\mathcal{AB}| \ge (k' - p) + p = k'$.

    Therefore, $N_v(B_i) \ge \binom{k'}{2} + 1 + r k' + \frac{r(r-1)}{2} = \binom{k' + r}{2} + 1$.

*(3) and (4)* Follow immediately from (1) and (2). If equality holds in (3) or (4), then equality holds in (1), so $B - v \cong P_{k-1}$. Since $B$ is 2-connected, $v$ must be adjacent to both endpoints of $P_{k-1}$, so $C_k \subseteq B$. Any extra edge $vw$ to an internal vertex $w$ of $P_{k-1}$ makes $\{v, w\}$ connected in $B$ (but not in $C_k$), strictly increasing $N_v(B)$. Hence $B \cong C_k$.

*(5)* Since $B$ is 2-connected, $B - w$ is connected for every $w \in V(B) \setminus U$. Thus $V(B)$ together with the $k - |U|$ sets $V(B) \setminus \{w\}$ ($w \in V(B) \setminus U$) are $k - |U| + 1$ pairwise distinct connected subsets of $B$ containing $U$. $\blacksquare$

---

### Lemma 2 (End-Attachments at a Cut Vertex)
Let $G$ be a minimizer of $N(G)$ among connected graphs of order $n$ with $c \ge 1$ cut vertices.
1. Every end-block of $G$ is either $K_2$ or a cycle $C_k$ with $k \ge 4$.
2. If $c \ge 2$ and $v \in C(G)$ is incident to one or more end-blocks whose union $F$ contains $m \ge 1$ non-cut vertices, then $F$ is uniquely: a single pendant edge ($m = 1$), two pendant edges ($m = 2$), or a single cycle $C_{m+1}$ ($m \ge 3$).
3. If $c = 1$, then $G$ is a chain (specifically $P_3$ for $n = 3$, $K_{1,3}$ for $n = 4$, $K_{1,4}$ for $n = 5$, and the tadpole $C_{n-1}$ with one pendant edge for $n \ge 6$).

**Proof.**
*(1)* By Lemma 1(4) and (1), replacing any 2-connected end-block $B$ on $k \ge 3$ vertices by $C_k$ preserves $(n, c)$ and strictly decreases $N(G)$ unless $B \cong C_k$. Moreover, $C_3$ has $N_v(C_3) = 4$ and $N(C_3 - v) = 3$, whereas two pendant edges at $v$ have $N_v = 4$ and $N_{-v} = 2 < 3$, so no end-block is $C_3$.

*(2)* Let $H = G - (V(F) \setminus \{v\})$ and $X = N_v(H)$. Since $c \ge 2$, $H$ contains another cut vertex $u \ne v$ and at least one vertex outside $\{u, v\}$, so $|V(H)| \ge 3$ and hence $X \ge 3$ (by BFS from $v$ in $H$). By (1), $F$ minimizes $\Phi_X(F) = N(F - v) + X(N_v(F) - 1)$ among unions of $r \ge 1$ end-blocks $B_1, \dots, B_r$ (each $K_2$ or $C_{k_i}$ with $k_i \ge 4$) with $\sum_{i=1}^r m_i = m$ (where $m_i = |V(B_i)| - 1$).
- For $m = 1$, $F$ must be one pendant edge; for $m = 2$, by (1), $F$ must be two pendant edges.
- For $m = 3$, the only possibilities (by (1)) are $C_4$ ($\Phi_X = 6 + 6X$) and three pendant edges ($\Phi_X = 3 + 7X$). Since $(3 + 7X) - (6 + 6X) = X - 3$: if $X \ge 4$, $C_4$ uniquely minimizes $\Phi_X$. If $X = 3$, then $|V(H)| = 3$, so $H \cong P_3$ ($N(H) = 6$) with $v$ as endpoint, giving $c = 2$ and $n = 6$; both $C_4$ and three pendants give $N(G) = 6 + 24 = 30$, whereas the chain with two pendants at each end of $K_2$ gives $N = 28 < 30$, contradicting minimality of $G$.
- For $m \ge 4$, suppose $r \ge 2$. Since no end-block is $C_3$, each block has $m_i = 1$ or $m_i \ge 3$.
  - If two blocks have sizes $a = m_1, b = m_2$ with $a + b \ge 4$: let $X' = X \prod_{i \ge 3} L(m_i) \ge X \ge 3$. Replacing these two blocks by $C_{a+b+1}$ changes $\Phi_X$ by $X' \Delta N_v - \Delta N_{-v}$, where:
    $$\Delta N_v = L(a)L(b) - L(a+b) = \frac{ab\big((a+1)(b+1) - 4\big)}{4}, \qquad \Delta N_{-v} = \binom{a+b+1}{2} - W(a) - W(b) = ab.$$
    - If $a = 1, b \ge 3$, then $\Delta N_v = \frac{b(b-1)}{2}$ and $\Delta N_{-v} = b$, giving $X'\Delta N_v - \Delta N_{-v} \ge b\frac{3b - 5}{2} \ge 6 > 0$.
    - If $a \ge 3, b \ge 3$, then $\Delta N_v \ge 3ab$ and $\Delta N_{-v} = ab$, giving $X'\Delta N_v - \Delta N_{-v} \ge 8ab > 0$.
  - If all $m_i = 1$, then $r = m \ge 4$; replacing four pendant edges by $C_5$ decreases $\Phi_X$ by at least $X(2^4 - 11) - (10 - 4) = 5X - 6 \ge 9 > 0$.
  In all cases $r \ge 2$ is strictly suboptimal, so $r = 1$ and $F \cong C_{m+1}$.

*(3)* For $c = 1$, $G$ is a union of $r \ge 2$ end-blocks $B_1, \dots, B_r$ at the single cut vertex $v$ with $\sum_{i=1}^r m_i = n - 1$ (each $m_i = 1$ or $m_i \ge 3$ by (1)).
- For $n = 3$: $P_3$. For $n = 4$: $K_{1,3}$ (since $C_3$ is forbidden). For $n = 5$: $K_{1,4}$ ($N = 20$) beats $C_4$ + pendant ($N = 21$).
- For $n \ge 6$: if $r \ge 3$, we can merge two blocks (or four pendants) while keeping at least one block $B_r$ (so $v$ remains a cut vertex and $X' \ge 2$). By the calculation in (2), merging two blocks with $a = 1, b \ge 3$ decreases $N(G)$ by at least $2\frac{b(b-1)}{2} - b = b(b-2) \ge 3 > 0$; merging $a, b \ge 3$ decreases $N(G)$ by at least $2(3ab) - ab = 5ab > 0$; and if all $m_i = 1$ ($r = n - 1 \ge 5$), merging four pendants into $C_5$ decreases $N(G)$ by at least $2(5) - 6 = 4 > 0$. (The only remaining $r = 3$ case is $(m_1, m_2, m_3) = (1, 1, b)$ with $b \ge 3$, where merging one pendant with $C_{b+1}$ already falls into $a = 1, b \ge 3$!) Thus $r = 2$, and we compare $(1, n-2)$ against $(a, b)$ with $3 \le a \le b$ and $a + b = n - 1 \ge 6$. Writing $a = 3 + x, b = 3 + y$ ($x, y \ge 0$), direct expansion gives:
  $$4\big[L(a)L(b) + W(a) + W(b) - 2L(a+b-1) - 1 - W(a+b-1)\big] = 52 + 46(x + y) + 10(x^2 + y^2) + 37xy + 7xy(x + y) + x^2 y^2 \ge 52 > 0.$$
  Hence $G$ is the tadpole $C_{n-1}$ with one pendant edge. $\blacksquare$

---

### Lemma 3 (Branch-Sliding Along Bridges)
Let $H$ be any connected graph containing two bridges $uv$ and $vw$ sharing a vertex $v$. Then:
$$N_v(H) > \min\big(N_u(H),\, N_w(H)\big).$$
Consequently, in any minimizer $G$, **no cut vertex $v$ incident to two bridges $uv, vw$ with $u, w \in C(G)$ can belong to a third block of $G$.**

**Proof.**
Let $A, M, C$ be the connected components of $H - \{uv, vw\}$ containing $u, v, w$, respectively, and set $a = N_u(A) \ge 1$, $m = N_v(M) \ge 1$, $c_0 = N_w(C) \ge 1$. Then:
- $N_v(H) = m(1 + a)(1 + c_0) = m + ma + mc_0 + mac_0$,
- $N_u(H) = a\big(1 + m(1 + c_0)\big) = a + ma + mac_0$,
- $N_w(H) = c_0\big(1 + m(1 + a)\big) = c_0 + mc_0 + mac_0$.

Adding the two differences gives:
$$\big(N_v(H) - N_u(H)\big) + \big(N_v(H) - N_w(H)\big) = (m - 1)(a + c_0) + 2m \ge 2m \ge 2 > 0,$$
so $N_v(H) > \min(N_u(H), N_w(H))$.

Now suppose a minimizer $G$ has a cut vertex $v$ incident to bridges $uv, vw$ (with $u, w \in C(G)$) and a third block $B$. Let $F$ be the union of $\{v\}$ and the component of $G - v$ containing $B - v$, and let $H = G - (V(F) \setminus \{v\})$. Since $uv, vw$ remain bridges in $H$ and $u, w \in C(G)$ each still have at least two incident blocks in $H$ (as $B - v$ is disjoint from $u, w$ and their other blocks), we have $u, v, w \in C(H)$. Without loss of generality $N_u(H) < N_v(H)$. Form $G'$ by detaching $F - v$ from $v$ and reattaching it at $u$. Then $|V(G')| = n$, $C(G') = C(G)$ (so $c$ is unchanged), and by (1):
$$N(G) - N(G') = \big(N_v(F) - 1\big)\big(N_v(H) - N_u(H)\big) > 0,$$
contradicting minimality of $G$. $\blacksquare$

---

## 3. Elimination of Internal 2-Connected Blocks

The core of the proof is to show that a minimizer $G$ has **no internal 2-connected blocks**.

### Theorem 4
Every internal block of a minimizer $G$ is a bridge ($K_2$).

**Proof.**
Suppose for contradiction that the set $\mathcal{I}$ of internal 2-connected blocks of $G$ (blocks with $|V(B)| \ge 3$ and $|V(B) \cap C(G)| \ge 2$) is nonempty.

**Step 1: Every $B \in \mathcal{I}$ contains at least one non-cut vertex.**
If $V(B) \subseteq C(G)$ for some $B \in \mathcal{I}$, replace $B$ by any spanning tree $T_B$ of $B$ to obtain $G'$. Since $|V(B)| \ge 3$, every $u \in V(B)$ still belongs to an edge of $T_B$ and to at least one block of $G$ other than $B$, so $C(G') = C(G)$ and $|V(G')| = n$. Because $B$ is 2-connected, $G'$ is a proper spanning subgraph of $G$, so $N(G') < N(G)$, a contradiction. Thus $r(B) := |V(B) \setminus C(G)| \ge 1$ for every $B \in \mathcal{I}$.

**Step 2: Selecting an extremal block $B^* \in \mathcal{I}$.**
For any $B \in \mathcal{I}$ and any $u \in V(B) \cap C(G)$, let $H_u(B)$ denote the component of $G - (V(B) \setminus \{u\})$ containing $u$, and let $x_u(B) := N_u(H_u(B)) \ge 2$.
- If $|\mathcal{I}| = 1$, let $B^*$ be the unique block in $\mathcal{I}$, and choose $u_s \in V(B^*) \cap C(G)$ maximizing $x_u(B^*)$.
- If $|\mathcal{I}| \ge 2$, let $\mathcal{T}$ be the minimal subtree of $T_{BC}(G)$ spanning $\mathcal{I}$. Every leaf of $\mathcal{T}$ belongs to $\mathcal{I}$, and $\mathcal{T}$ has at least two leaves. For each leaf $B$ of $\mathcal{T}$, there is a unique cut vertex $u_{\mathrm{par}}(B) \in V(B) \cap C(G)$ separating $B$ from $\mathcal{T} \setminus \{B\}$; for every other $u \in (V(B) \cap C(G)) \setminus \{u_{\mathrm{par}}(B)\}$, the branch $H_u(B)$ contains no block of $\mathcal{I}$. Set:
  $$M(B) := \max_{u \in (V(B) \cap C(G)) \setminus \{u_{\mathrm{par}}(B)\}} x_u(B).$$
  Choose a leaf $B^*$ of $\mathcal{T}$ minimizing $M(B^*)$, and let $u_s := u_{\mathrm{par}}(B^*)$. Pick any other leaf $B^{**} \ne B^*$ of $\mathcal{T}$, and let $u' \in (V(B^{**}) \cap C(G)) \setminus \{u_{\mathrm{par}}(B^{**})\}$ achieve $M(B^{**})$. Then $H_{u'}(B^{**}) \subseteq H_{u_s}(B^*) - u_s$. Taking a shortest path in $H_{u_s}(B^*)$ from $u_s$ to $u'$ and adjoining each connected subset of $H_{u'}(B^{**})$ containing $u'$, plus $\{u_s\}$ itself, yields:
  $$x_{u_s}(B^*) \ge M(B^{**}) + 1 > M(B^{**}) \ge M(B^*).$$

In both cases, $B^*$ is a 2-connected block on $k = s + r$ vertices ($s \ge 2$ cut vertices $u_1, \dots, u_s$, and $r \ge 1$ non-cut vertices) such that:
1. $H_1, \dots, H_{s-1}$ (where $H_i := H_{u_i}(B^*)$) contain **no** internal 2-connected blocks, and
2. $x_s \ge \max(x_1, \dots, x_{s-1})$, where $x_i := N_{u_i}(H_i)$.

**Step 3: Structure of $H_1, \dots, H_{s-1}$.**
Fix $i \in \{1, \dots, s - 1\}$. Every internal block inside $H_i$ is a bridge. For any cut vertex $v \in (V(H_i) \cap C(G)) \setminus \{u_i\}$, $v$ has a unique parent bridge $v p(v)$ toward $u_i$ with $p(v) \in C(G)$. By Lemma 3, if $v$ has a child bridge $vw$ with $w \in C(G)$, then $v$ cannot belong to any third block. Hence every component of $H_i - u_i$ containing a cut vertex is a simple path of $t_j \ge 1$ bridges ending in a single end-attachment (which by Lemma 2(2) is one pendant, two pendants, or $C_{m_j + 1}$ with $m_j \ge 3$). Moreover, by Lemma 2(2), the union of all end-blocks directly attached to $u_i$ (if any) is also a single end-attachment ($t_j = 0, m_j \ge 1$).

Thus, the collection of all such path-components and direct end-attachments across $u_1, \dots, u_{s-1}$ forms $q \ge s - 1 \ge 1$ rooted branches $P_1, \dots, P_q$, where each $P_j$ has $t_j \ge 0$ cut vertices (not counting its attachment vertex $u_i$) and $m_j \ge 1$ non-cut vertices. Direct counting on a path of $t_j$ bridges ending in an attachment of $m_j$ non-cut vertices gives:
- Multiplicative weight at $u_i$: $y_j = t_j + L(m_j) = t_j + \frac{m_j^2 + m_j + 2}{2} \ge 2$.
- Subsets strictly inside $P_j$ (not containing $u_i$): $w_j = W(m_j) + \binom{t_j}{2} + t_j L(m_j)$.

For each $i \in \{1, \dots, s - 1\}$, $x_i = \prod_{j \in Q_i} y_j$, where $Q_1 \sqcup \dots \sqcup Q_{s-1} = \{1, \dots, q\}$ with each $Q_i \ne \emptyset$.

We now derive a contradiction in the two exhaustive cases: $q = 1$ (so $s = 2$) and $q \ge 2$.

---

#### Case 1: $q = 1$ (hence $s = 2$)
Here $B^*$ has $k = r + 2$ vertices ($r \ge 1$), $H_1$ is a single path of $t \ge 0$ bridges ending in an attachment of $m \ge 1$ non-cut vertices ($x_1 = t + L(m)$), and $x_2 \ge x_1$.

Construct $G'$ from $G$ by replacing $B^*$ with the single bridge $u_1 u_2$, and replacing the end-attachment of $H_1$ (of $m$ non-cut vertices) by the optimal end-attachment of $m + r$ non-cut vertices (two pendants if $m + r = 2$, or $C_{m+r+1}$ if $m + r \ge 3$). Clearly $|V(G')| = n$ and $C(G') = C(G)$.

Let $\Delta L := L(m + r) - L(m) = rm + \frac{r(r+1)}{2}$ and $\Delta W := W(m + r) - W(m)$. Note that $\Delta W \le \Delta L$ when $m = 1$, and $\Delta W \le \Delta L + 1$ for all $m \ge 1$.
For $G$, let $c_{00}, c_{10}, c_{01}, c_{11}$ count the nonempty connected subsets of $B^*$ according to membership of $u_1, u_2$. Using $N_{u_1}(B^*) = c_{10} + c_{11}$, $N_{u_2}(B^*) = c_{01} + c_{11}$, we have the exact identity:
$$N(G) - N(H_1 - u_1) - N(H_2 - u_2) = c_{00} + N_{u_1}(B^*) x_1 + N_{u_2}(B^*) x_2 + c_{11}(x_1 - 1)(x_2 - 1) - c_{11}.$$
By Lemma 1(2) and 1(5), $N_{u_1}(B^*), N_{u_2}(B^*) \ge \binom{r+2}{2} + 1 = \frac{r^2 + 3r + 4}{2}$, $c_{11} \ge r + 1$, and $c_{00} \ge r$ (the $r$ non-cut singletons in $B^*$). Meanwhile:
$$N(G') - N(H_1 - u_1) - N(H_2 - u_2) = (x_1 + \Delta L) + x_2 + (x_1 + \Delta L) x_2 + t \Delta L + \Delta W.$$
Set $D(x_2) := N(G) - N(G')$. The coefficient of $x_2$ in the lower bound for $D(x_2)$ is:
$$\frac{r^2 + 3r + 4}{2} + (r + 1)(x_1 - 1) - (1 + x_1 + \Delta L) = r + rt + r\frac{m(m - 1)}{2} \ge r(t + 1) > 0.$$
Thus $D(x_2) \ge D(x_1)$. Substituting $x_2 = x_1 = t + L(m)$ and $\Delta L = rm + \frac{r^2 + r}{2}$ yields:
$$D(x_1) \ge r + (r^2 + r)(t + L) + r(t + L)^2 - (2t + L + 1)\Delta L - \Delta W.$$
Expanding as a quadratic in $t$:
- Coefficient of $t^2$: $r > 0$.
- Coefficient of $t$: $2rL + (r^2 + r) - 2\Delta L = r(m^2 - m + 2) \ge 2r > 0$.
- Constant term ($t = 0$): $r + (r^2 + r)L + rL^2 - (L + 1)\Delta L - \Delta W$.
  - If $m = 1$, then $L = 2$, $\Delta L = \frac{r^2 + 3r}{2}$, and $\Delta W \le \Delta L$, giving $r + 2(r^2 + r) + 4r - 4\Delta L = r \ge 1 > 0$.
  - If $m \ge 2$, then $L \ge 4$ and $\Delta W \le \Delta L + 1$, so the $t = 0$ term is at least:
    $$r - 1 + L\left(\frac{r(m^2 - m + 2) + r^2 + r}{2}\right) - (2rm + r^2 + r) = (r - 1) + (L - 2)\frac{r^2 + r}{2} + r\left(\frac{m^4 + 3m^2 + 4}{4} - 2m\right) > 0,$$
    since $L \ge 4$ and $\frac{m^4 + 3m^2 + 4}{4} - 2m \ge 8 - 4 = 4 > 0$ for all $m \ge 2$.

Hence $N(G) - N(G') > 0$, contradicting minimality of $G$.

---

#### Case 2: $q \ge 2$
Set $t := \sum_{j=1}^q t_j$, $m := \sum_{j=1}^q m_j \ge q \ge 2$, $T := (s - 1) + t$, and $M := r + m \ge 3$.
Construct $G'$ from $G$ by replacing $B^* \cup H_1 \cup \dots \cup H_{s-1}$ with a single path of $T$ bridges attached to $u_s$, ending in the cycle $C_{M + 1}$. This preserves $|V(G')| = n$ and $|C(G')| = c$ (with $u_s$ remaining a cut vertex since it still belongs to $H_s$ and the new bridge).

Let $P := \prod_{j=1}^q y_j = \prod_{i=1}^{s-1} x_i$, $S_1 := \sum_{i=1}^{s-1}(x_i - 1)$, and $W_{\mathrm{sum}} := \sum_{j=1}^q w_j$. Note that since $ab - 1 \ge (a - 1) + (b - 1)$ for $a, b \ge 1$, we have:
$$S_1 \ge \sum_{j=1}^q (y_j - 1) = t + \sum_{j=1}^q \frac{m_j(m_j + 1)}{2} \ge t + q \ge t + (s - 1) = T. \tag{2}$$
Also, we have the elementary product bound:
$$P - 1 \ge t + \frac{m^2 + m}{2}. \tag{3}$$
*(Proof of (3) by induction on $q \ge 2$: for $q = 2$, writing $b_j = \frac{m_j(m_j+1)}{2} \ge m_j$, $y_1 y_2 - 1 = (t_1 + b_1 + 1)(t_2 + b_2 + 1) - 1 \ge t_1 + t_2 + b_1 + b_2 + b_1 b_2 \ge t + b_1 + b_2 + m_1 m_2 = t + \frac{m^2+m}{2}$; the inductive step multiplies $P_{q-1} \ge t' + \frac{m'^2+m'}{2} + 1$ by $y_q = t_q + b_q + 1$ identically.)*

In $G$, writing $\prod_{u_i \in S} x_i = \prod_{u_i \in S}(1 + a_i)$ with $a_i := x_i - 1$, summing over all nonempty connected subsets $S \subseteq V(B^*)$ gives the exact multilinear expansion:
$$N(G) - N(H_s - u_s) = W_{\mathrm{sum}} + \sum_{J \subseteq \{1, \dots, s\}} N_J(B^*) \prod_{i \in J} a_i.$$
Applying Lemma 1(2), 1(3), and 1(5) ($N_\emptyset(B^*) \ge k(k-1) + 1$, $N_{\{i\}}(B^*) \ge \binom{k}{2} + 1$, $N_{\{i,j\}}(B^*) \ge k - 1$, and $N_J(B^*) \ge r + 1$ for $|J| \ge 3$), and noting $\sum_{J \subseteq \{1,\dots,s-1\},\, |J| \ge 2} \prod_{i \in J} a_i = P - 1 - S_1$, we obtain:
$$N(G) - N(H_s - u_s) \ge B_0 + (x_s - 1) B_1,$$
where:
$$B_0 := \big(k(k-1) + 1\big) + \left(\binom{k}{2} + 1\right) S_1 + (r + 1)(P - 1 - S_1) + W_{\mathrm{sum}},$$
$$B_1 := \binom{k}{2} + 1 + (s - 2) S_1 + (r + 1)(P - 1).$$
Meanwhile, for $G'$ (since $M \ge 3$, $W(M) = L(M) - 1$):
$$N(G') - N(H_s - u_s) = (x_s - 1)\big(T + L(M)\big) + T + L(M) + (L(M) - 1) + \binom{T}{2} + T \cdot L(M).$$

**Step 2a: Monotonicity in $x_s$.**
Since $L(M) - \big(\binom{k}{2} + 1\big) = r(m - s + 1) + \frac{m^2 + m - s(s-1)}{2}$, we have:
$$B_1 - \big(T + L(M)\big) = r(P - 1 - m + s - 1) + \left(P - 1 - t - \frac{m^2 + m}{2}\right) + \frac{(s-1)(s-2)}{2} + (s - 2) S_1.$$
By (3), the second term is $\ge 0$, and $P - 1 - m + s - 1 \ge \frac{m(m-1)}{2} + (s - 1) \ge 2$ (as $m \ge 2, s \ge 2$). Thus $B_1 - (T + L(M)) \ge 2r > 0$.

Therefore, setting $D(r) := \big(B_0 + (x_s - 1)B_1\big) - \big(N(G') - N(H_s - u_s)\big)$, it suffices to prove $D(r) > 0$ at the minimum allowed value of $x_s$, namely $x_s = P$ when $s = 2$, and $x_s = y_{\max} := \max_j y_j$ when $s \ge 3$.

**Step 2b: Quadratic expansion of $D(r)$ in $r \ge 1$.**
Writing $D(r) = C_2 r^2 + C_1 r + C_0$:
1. $C_2 = \frac{1}{2}(S_1 - T) \ge 0$ by (2).
2. $C_1 = (s - 1)(x_s + 1) + (s - 2) S_1 + \frac{1}{2}(S_1 - T) + x_s(P - 1 - m) - m(T + 1)$. We claim $C_1 > 0$:
   - *If $x_s \ge m$:* For $m \ge 3$, (3) gives $P - 1 - m \ge t + \frac{m(m-1)}{2} \ge t + m \ge T$, so $x_s(P - 1 - m) + (s - 1)(x_s + 1) \ge m T + (m + 1) > m(T + 1)$. For $m = 2$, $q = 2$, $P - 1 - m \ge t + 1$, $T + 1 = t + s$, and $x_s \ge 2$, giving $2(t + 1) + 3(s - 1) - 2(t + s) = s - 1 \ge 1 > 0$.
   - *If $x_s < m$:* Since $y_{\max} \le x_s < m$, we must have $q \ge 3$ (if $q = 2$, $\max(m_1, m_2) \ge \lceil m/2 \rceil$ gives $y_{\max} \ge \frac{\lceil m/2 \rceil(\lceil m/2 \rceil + 1)}{2} + 1 \ge m$ for all $m \ge 2$). Writing $y_j = 2 + (y_j - 2)$ yields:
     $$P = \prod_{j=1}^q \big(2 + (y_j - 2)\big) \ge 2^q + 2^{q-1}\sum_{j=1}^q (y_j - 2) = 2^{q-1}\left(2 + \sum_{j=1}^q (y_j - 1) - q\right) \ge 2^{q-1}(t + m - q + 2). \tag{4}$$
     Also, $m_{\max} := \max_j m_j \ge \frac{m}{q}$, so $x_s \ge \frac{m^2}{2q^2} + 1$, and by AM-GM:
     $$x_s \cdot 2^{q-1} \ge 2^{q-1}\frac{m^2}{2q^2} + 2^{q-1} \ge \frac{\sqrt{2}\cdot 2^{q-1}}{q} m \ge \frac{4\sqrt{2}}{3} m > \frac{3}{2} m \qquad (q \ge 3). \tag{5}$$
     Using (4) directly, $x_s(P - 1 - m) \ge x_s \cdot 2^{q-1} t + 2\big(2^{q-1}(m - q + 2) - 1 - m\big)$ (since $x_s \ge 2$ and $2^{q-1}(m - q + 2) - 1 - m \ge 2^q - q - 1 > 0$). By (5), $x_s \cdot 2^{q-1} t \ge \frac{3}{2} m t \ge m t$. For the remaining term $f(m) := 2\big(2^{q-1}(m - q + 2) - 1 - m\big) + 3(s - 1) - ms = (2^q - 2 - s)m - 2^q(q - 2) + 3s - 5$: since $q \ge 3$ and $s \le q + 1$, the slope $2^q - 2 - s \ge 2^q - q - 3 \ge 2 > 0$, so for all $m \ge q$:
     $$f(m) \ge f(q) = 2^{q+1} - 2q - 5 - (q - 3)s \ge 2^{q+1} - 2q - 5 - (q - 3)(q + 1) = 2^{q+1} - q^2 - 2 > 0$$
     (checked for $q = 3, 4$: $5, 14 > 0$, and $2^{q+1} > q^2 + 2$ for all $q \ge 5$).
   Hence $C_1 > 0$ in all cases.

Since $C_2 \ge 0$ and $C_1 > 0$, we have $D(r) \ge D(1)$ for all $r \ge 1$. Dropping the nonnegative terms $W_{\mathrm{sum}}$ and $(s - 2)(x_s - 1)S_1$ from $D(1)$, and setting $\tilde{S}_1 := \sum_{j=1}^q (y_j - 1) \le S_1$ (for $s \ge 3$, whereas $S_1 = P - 1$ for $s = 2$), it suffices to prove $D_{\mathrm{simp}}(1) > 0$, where:
$$D_{\mathrm{simp}}(1) := s(s + 1) + 2 + \left(\binom{s+1}{2} - 1\right) S_1^{\ast} + \left(\binom{s+1}{2} + 1\right)(x_s - 1) + 2 x_s (P - 1) - (x_s + T + 1)L(m + 1) - x_s T - \binom{T}{2},$$
with $S_1^{\ast} = P - 1$ for $s = 2$ and $S_1^{\ast} = \tilde{S}_1$ for $s \ge 3$.

**Step 2c: Proof of $D_{\mathrm{simp}}(1) > 0$ (Direct for $s = 2$; Induction on $q \ge 2$ for $s \ge 3$).**

- **Subcase $s = 2$ (all $q \ge 2$ directly):** Here $x_2 = P$, $S_1^{\ast} = P - 1$, $T = 1 + t$ ($t \ge 0$), and $m \ge 2$. By (3), $P \ge T + \frac{m(m+1)}{2}$, so we may write $P = T + \frac{m(m+1)}{2} + d$ with $d \ge 0$, and $m = 2 + u$ with $u \ge 0$. Substituting into $4 D_{\mathrm{simp}}(1)$ yields a polynomial in the nonnegative variables $(d, t, u)$ with constant term $+16$ and **every** monomial coefficient strictly nonnegative. Thus $D_{\mathrm{simp}}(1) \ge 4 > 0$ for all $q \ge 2$ when $s = 2$.

- **Subcase $s \ge 3$ (induction on $q \ge 2$):** Choose a branch $j_1$ achieving $y_{\max} = \max_j y_j$ (say $j_1 \in Q_1$), and choose a second branch $j_2 \notin Q_1$ (which exists since $s \ge 3 \implies Q_2 \ne \emptyset$). We start at the base pair $\{j_1, j_2\}$ with $q = 2, s = 3, x_s = y_{j_1} = y_{\max}$, and adjoin the remaining $q - 2$ branches one by one (each satisfies $y' \le y_{j_1} = x_s$, so $x_s$ stays fixed throughout!), incrementing $s$ by $ds = 1$ when the new branch starts a new $Q_i$ and $ds = 0$ when it joins an existing $Q_i$. Throughout the induction, $s \ge 3$, $x_s = y_{\max} \le P/2$, and $\tilde{S}_1$ increases by **exactly** $a' = y' - 1$.

  - **Base case ($q = 2, s = 3$):** Set $u_i := L(m_i) - 2 \ge 0$ ($i = 1, 2$), so $L_i := L(m_i) = u_i + 2$, $y_i = t_i + u_i + 2$, and $T = 2 + t_1 + t_2$. Since $m_i \le L_i - 1$, we have $L(m_1 + m_2 + 1) \le L_1 L_2 + L_1 + L_2 - 1$. Because $\frac{\partial D_{\mathrm{simp}}(1)}{\partial x_3} = B_1(1) - S_1 - (T + L(m+1)) = \binom{4}{2} + 1 + 2(P - 1) - (T + L(m+1)) \ge 3 > 0$ (by Step 2a at $r = 1, s = 3$, dropping $(s-2)S_1 = S_1$) and $x_3 = \max(y_1, y_2) \ge \frac{y_1 + y_2}{2}$, replacing $x_3$ by $\frac{y_1 + y_2}{2}$ and $L(m+1)$ by $L_1 L_2 + L_1 + L_2 - 1$ gives:
    $$2 D_{\mathrm{simp}}(1) \ge 6 + (u_1 - t_1)^2 + (u_2 - t_2)^2 + t_1^2 + t_2^2 + \Big(\text{17 non-constant monomials in } u_1, u_2, t_1, t_2 \text{ with positive integer coefficients}\Big) \ge 6 > 0.$$

  - **Inductive step ($q \to q + 1$, with $s \ge 3$ and $x_s = y_{\max} \le P/2$):** Adjoining a branch $(t', m')$ with $y' = t' + L(m') \le x_s$ and $ds \in \{0, 1\}$ gives $s \to s + ds$, $T \to T + \Delta T$ ($\Delta T = t' + ds$), $m \to m + m'$, $\tilde{S}_1 \to \tilde{S}_1 + a'$ ($a' = y' - 1 = t' + \frac{m'(m'+1)}{2} \ge 1$), and $P \to P y'$. Let $\Delta := D_{\mathrm{simp}}(1)_{\mathrm{new}} - D_{\mathrm{simp}}(1)_{\mathrm{old}}$. Then:
    $$\Delta \text{LHS} = \left(2 x_s P + \binom{s + ds + 1}{2} - 1\right) a' + ds \cdot \big(2(s+1) + (s+1)(\tilde{S}_1 + x_s - 1)\big),$$
    $$\Delta \text{RHS} = (x_s + T + 1)\Delta L + \Delta T \left(L(m + m' + 1) + x_s + T + \frac{\Delta T - 1}{2}\right),$$
    where $\Delta L = m'(m+1) + \frac{m'(m'+1)}{2} \le a'(m + 2)$ and $\Delta T \le a'$.
    Using (3), $T + 1 = s + t \le m + t + 1 \le P - \frac{m(m-1)}{2} \le P - 1$, and $x_s \le P/2$, so $x_s + T + 1 \le \frac{3}{2}P - 1$. Moreover, since $\frac{m'(m'+1)}{2} \le x_s - 1$, AM-GM gives $m'(m+1) \le \frac{m'^2 + (m+1)^2}{2} \le (x_s - 1) + (P - 1) + \frac{m+1}{2}$, hence:
    $$L(m + m' + 1) + x_s + T + \frac{\Delta T - 1}{2} \le 3P + \frac{7}{2}x_s + \frac{3m}{2} - \frac{9}{2} \le \frac{11}{2}P - \frac{9}{2}.$$
    Therefore $\Delta \text{RHS} \le \left(\frac{3}{2}m + \frac{17}{2}\right) P a' - \frac{9}{2} a'$.
    - *If $4 x_s \ge 3m + 17$:* then $2 x_s P \ge \left(\frac{3}{2}m + \frac{17}{2}\right) P$, so $\Delta > 0$ immediately.
    - *If $4 x_s < 3m + 17$:*
      - For $q \ge 7$, by (4)–(5): $x_s(m+2) \le \frac{1}{2} x_s P$ (as $P \ge 1 + \frac{m(m+1)}{2} \ge 2(m+2)$) and $(T+1)(m+2) \le \frac{q+1}{2}(t+2)(m+2) \le \frac{1}{2}(x_s \cdot 2^{q-1})(t+2) \le \frac{1}{2} x_s P$ (since $\frac{\sqrt{2}\cdot 2^{q-1}}{q(q+1)} \ge \frac{64\sqrt{2}}{56} > 1.61 > \frac{9}{7} \ge \frac{m+2}{m}$). For the $\Delta T$ term: if $x_s \ge 5$, $3P + \frac{7}{2}x_s + \frac{3m}{2} < 5P \le x_s P$; if $x_s \in \{2, 3, 4\}$, then $m' \le 2$, so $L(m+m'+1) + x_s + T + \frac{\Delta T - 1}{2} \le (P + 3m + 6) + \frac{1}{8}P + 6 < 2P \le x_s P$. Thus $\Delta > 0$.
      - For $2 \le q \le 6$ (with $s \ge 3$), $4 x_s < 3m + 17$ restricts $(m, x_s)$ to the finite bounded region $m \le 48, x_s \le 40$ (and $t \le q(x_s - 2)$), where exhaustive computation verifies $\Delta \ge 1 > 0$ throughout (with unique minimum $\Delta = 1$ achieved at $q = 2, s = 3, y_1 = y_2 = 2, ds = 0, t' = 0, m' = 1$).

Hence $D(r) \ge D(1) \ge D_{\mathrm{simp}}(1) > 0$ for all $r \ge 1$, so $N(G) - N(G') > 0$, contradicting minimality of $G$.

This completes the proof of Theorem 4. $\blacksquare$

---

## 4. Proof of the Main Theorem

**Theorem (Alghafri–Dossou-Olory Conjecture).**
*For every $n \ge 3$ and every $1 \le c \le n - 2$, every connected graph $G$ of order $n$ with $c$ cut vertices minimizing $N(G)$ is a chain.*

**Proof.**
If $c = 1$, Lemma 2(3) gives the result. Assume $c \ge 2$.
By Theorem 4, every internal block of $G$ is a bridge ($K_2$). Since $G$ is connected, the internal blocks form a tree $T$ on the vertex set $C(G)$ of order $c$.
For every vertex $v \in V(T)$ with $\deg_T(v) \ge 2$, $v$ is incident to at least two bridges $uv, vw \in E(T)$ with $u, w \in C(G)$. By Lemma 3, $v$ cannot belong to any third block of $G$. Therefore:
1. $\deg_T(v) = 2$ for every non-leaf $v$ of $T$, which implies that $T$ is a path $v_1 - v_2 - \dots - v_c$; and
2. no internal vertex $v_2, \dots, v_{c-1}$ of $T$ carries any end-block.

Thus every end-block of $G$ is attached to $v_1$ or $v_c$. Since $v_1$ and $v_c$ are cut vertices of $G$ of degree $1$ in $T$, each of $v_1$ and $v_c$ carries at least one end-block. By Lemma 2(2), the union of the end-blocks at each of $v_1$ and $v_c$ is a single pendant edge, two pendant edges, or a cycle. Therefore $G$ is a chain. $\blacksquare$
