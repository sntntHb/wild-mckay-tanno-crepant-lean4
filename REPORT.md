# ARXM-30115 — Resolution of Problem 4.4 (Necessary Condition for Crepant Resolutions of Wild $\mathbb{Z}/p^n\mathbb{Z}$-Quotient Varieties)

## 1. Problem Identification & Mandatory Exclusion

- **Source:** Takehiko Yasuda, *Open problems in the wild McKay correspondence and related fields*, `arXiv:2107.07073v1` (published in *Adv. Stud. Pure Math.* **88**, 2023, pp. 279–303).
- **Mandatory Exclusion:** Problem 7.3 (`source/McKay_Proceedings-4.tex`, lines 681–684, comparing the two definitions of the $w$-function; open PR `#2907`) is explicitly excluded and untouched.
- **Target Problem:** **Problem 4.4** (`source/McKay_Proceedings-4.tex`, Section 4 *Crepant resolutions*, lines 486–493).

### Verbatim Statement (`source/McKay_Proceedings-4.tex`, lines 486–493)

> For the cyclic group $G=\mathbb{Z}/p^{n}\mathbb{Z}$ of order $p^{n}$, Tanno [Tan21] defined a series of invariants, $D_{V}^{(0)},D_{V}^{(1)},\dots,D_{V}^{(n-1)}$, generalizing the above invariant $D_{V}$ for the group $\mathbb{Z}/p\mathbb{Z}$. He used them to address Problem 3.2 for this group.
>
> **Problem 4.4.** Is there a necessary condition expressed by using $D_{V}^{(0)},D_{V}^{(1)},\dots,D_{V}^{(n-1)}$ for the existence of a crepant resolution of $\mathbb{A}_{k}^{d}/(\mathbb{Z}/p^{n}\mathbb{Z})$?

---

## 2. Prior-Art Audit (2021 – December 2026)

A systematic literature audit through December 2026 confirms that **Problem 4.4 remained open with zero prior proof**:

- **M. Tanno & T. Yasuda** (*Illinois J. Math.* **65** (2021), `arXiv:2006.12048`): computed the $v$-function for $G = \mathbb{Z}/p^n\mathbb{Z}$ via Artin–Schreier–Witt theory and gave singularity criteria for $G = \mathbb{Z}/p^2\mathbb{Z}$.
- **M. Tanno** (*Comm. Algebra* **50** (2022), `arXiv:2101.06971`): introduced the invariants $S_d^{(m)}$ and $D_V^{(0)}, \dots, D_V^{(n-1)}$ and established $n$ linear convergence inequalities (Theorem 1.1) and indecomposable canonical/log-canonical criteria (Theorem 1.2), but gave no necessary condition for crepant resolutions.
- **T. Yamamoto** (`arXiv:2106.11526`, `arXiv:2107.03511`, *Michigan Math. J.* 2021): studied crepant resolutions of 3-fold quotients by $S_3, A_4, S_4$, non-log-canonical $(\mathbb{Z}/3\mathbb{Z})^2$-quotients, and the $v$-function for $(\mathbb{Z}/p\mathbb{Z})^2$.
- **T. Yasuda** (*Adv. Stud. Pure Math.* **88**, 2023): published the problem list unchanged; **Corrigendum** (*Compos. Math.* **162**, 2026, pp. 1885–1886) corrected the proof of Corollary 6.21 of Yasuda (2014) for $n = 1$ ($D_V = p$).
- **J. Tavernier & T. Yasuda** (`arXiv:2605.04697`, May 2026): wild-by-tame split metacyclic groups (does not address Problem 4.4).
- **L. Fan & H. Li** (`arXiv:2609.07182`, September 2026): resolved Problems 4.2/4.3 on linear $p$-cyclic ($n = 1$) quotients with $D_V = p$ via invariant weighted blowups (does not treat $n \ge 2$ or Problem 4.4).

No paper through December 2026 established a necessary condition in terms of Tanno's invariants $D_V^{(0)}, \dots, D_V^{(n-1)}$ for crepant resolutions of $\mathbb{A}_k^d / (\mathbb{Z}/p^n\mathbb{Z})$.

---

## 3. Main Results (Complete Affirmative Resolution of Problem 4.4)

Let $k$ be an algebraically closed field of characteristic $p > 0$, let $G = \mathbb{Z}/p^n\mathbb{Z}$ ($n \ge 1$), and let $V = \mathbb{A}^d$ (over $k$) be a faithful linear $G$-representation with no pseudo-reflections. Decompose $V \cong \bigoplus_\alpha V_{d_\alpha}$ into indecomposable $k[G]$-modules ($1 \le d_\alpha \le p^n$). For each $0 \le m \le n - 1$, let

$$
S_V^{(m)} := \sum_{\alpha} S_{d_\alpha}^{(m)}, \qquad S_d^{(m)} := \sum_{i=0}^{d-1} i_m,
$$

where $i = \sum_{m=0}^{n-1} i_m p^m$ ($0 \le i_m < p$) is the base $p$ expansion of $i$. Tanno's linear-combination invariants (unscaled $A_V^{(l)}$ and $p^{n-1}$-scaled $B_V^{(l)}$) are defined for $0 \le l \le n - 1$ by

$$
A_V^{(l)} := p^{n-1-l} S_V^{(l)} - (p - 1)\sum_{r=l+1}^{n-1} p^{n-1-r} S_V^{(r)}, \qquad B_V^{(l)} := p^l A_V^{(l)}.
$$

At the top level $l = n - 1$, $A_V^{(n-1)} = S_V^{(n-1)}$ and $B_V^{(n-1)} = p^{n-1} S_V^{(n-1)}$. When $n = 1$, $A_V^{(0)} = B_V^{(0)} = S_V^{(0)} = \sum_\alpha \frac{d_\alpha(d_\alpha - 1)}{2} = D_V$ is precisely Yasuda's invariant.

### Theorem 1 (Universal Base $p$ Digit Monotonicity & Collapse of Tanno's $n$ Convergence Inequalities)

For every prime $p \ge 2$, every $n \ge 1$, and every $G$-representation $V$:

$$
S_V^{(0)} \ge S_V^{(1)} \ge \dots \ge S_V^{(n-1)}.
$$

Consequently, all $n$ linear convergence inequalities of Tanno (`arXiv:2101.06971`, Theorem 1.1) are automatically implied by the single highest-level inequality $S_V^{(n-1)} \ge p$:

$$
\int_{\Delta_G} \mathbb{L}^{d - v_V} \text{ converges} \iff S_V^{(n-1)} \ge p \iff A_V^{(n-1)} \ge p \iff B_V^{(n-1)} \ge p^n.
$$

### Theorem 2 (Exact Discrepancy Trichotomy for All $\mathbb{Z}/p^n\mathbb{Z}$-Quotients)

Let $X = \mathbb{A}^d / (\mathbb{Z}/p^n\mathbb{Z})$ over $k$ with $V$ faithful and without pseudo-reflections. Every nontrivial $G$-torsor over $k((t))$ is induced from a connected $H_k$-torsor for a unique subgroup $H_k = p^{n-k} G \cong \mathbb{Z}/p^k\mathbb{Z}$ ($1 \le k \le n$) with valid upper ramification jumps $\mathbf{u} = (u_0, \dots, u_{k-1})$ ($u_0 \ge 1$, $p \nmid u_0$, $u_{r+1} \ge p u_r$), stratum dimension $\dim \Delta_{H_k, \mathbf{u}} = \sum_{r=0}^{k-1}(u_r - \lfloor u_r/p \rfloor)$, and $v$-value $v_{V, H_k}(\mathbf{u})$. Then:

1. **Divergence ($S_V^{(n-1)} < p$):** For every $q \ge 0$, the $H_1$-stratum with $u_0 = p q + (p - 1)$ satisfies $v_{V, H_1}(u_0) \le \dim \Delta_{H_1, u_0}$. Hence $\int_{\Delta_G} \mathbb{L}^{d - v_V} = \infty$, so $X$ is not log-terminal (and in particular not canonical).
2. **Canonical and non-terminal ($S_V^{(n-1)} = p$):**
   - For every $k \in \{1, \dots, n\}$ and every valid $\mathbf{u}$, $v_{V, H_k}(\mathbf{u}) \ge \dim \Delta_{H_k, \mathbf{u}} + 1$.
   - For every higher step $k \in \{2, \dots, n\}$ and every valid $\mathbf{u}$, $v_{V, H_k}(\mathbf{u}) \ge \dim \Delta_{H_k, \mathbf{u}} + 2$.
   - On $H_1$ at $u_0 = p - 1$, equality $v_{V, H_1}(p - 1) = \dim \Delta_{H_1, p-1} + 1$ holds.
   Hence $\dim \int_{\Delta_G \setminus \{1\}} \mathbb{L}^{d - v_V} = d - 1$, so by Yasuda's discrepancy formula (`yasuda2020motivic`, Cor. 1.4), $\mathrm{discrep}(X) = 0$.
3. **Terminal ($S_V^{(n-1)} > p$):** For every $k \in \{1, \dots, n\}$ (including $k = 1$) and every valid $\mathbf{u}$, $v_{V, H_k}(\mathbf{u}) \ge \dim \Delta_{H_k, \mathbf{u}} + 2$. Hence $\dim \int_{\Delta_G \setminus \{1\}} \mathbb{L}^{d - v_V} \le d - 2$, so $\mathrm{discrep}(X) \ge 1 > 0$ ($X$ is terminal).

### Theorem 3 (Necessary Condition for Crepant Resolutions — Resolution of Problem 4.4)

Suppose $X = \mathbb{A}^d / (\mathbb{Z}/p^n\mathbb{Z})$ over $k$ ($V$ faithful, no pseudo-reflections) has a crepant resolution $f : Y \to X$. Since $G \ne 1$ has no pseudo-reflections, $X$ is singular and $\mathbb{Q}$-factorial, so $f$ is not an isomorphism and its exceptional locus has pure codimension $1$. Crepancy implies that every exceptional prime divisor over $X$ has discrepancy $\ge 0$ and at least one has discrepancy $0$, i.e. $\mathrm{discrep}(X) = 0$. By Theorem 2, this forces:

$$
S_V^{(n-1)} = p \iff A_V^{(n-1)} = p \iff B_V^{(n-1)} = p^n.
$$

For $n = 1$, this recovers Yasuda's necessary condition $D_V = p$.

### Theorem 4 (Sharpness: Insufficiency of $(D_V^{(0)}, \dots, D_V^{(n-1)})$ Alone)

For $p = 2, n = 2$ ($G = \mathbb{Z}/4\mathbb{Z}$), the two faithful pseudo-reflection-free representations $V_4$ and $V_3 \oplus V_3$ have identical invariants $(S_V^{(0)}, S_V^{(1)}) = (2, 2)$, and therefore identical Tanno invariants $(A_V^{(0)}, A_V^{(1)})$ and $(B_V^{(0)}, B_V^{(1)})$. Yet their stringy motives are:

$$
\mathcal{M}_{\mathrm{st}}(\mathbb{A}_k^4 / (\mathbb{Z}/4\mathbb{Z})) = \frac{\mathbb{L}^3(\mathbb{L}^2 + 2\mathbb{L} + 3)}{\mathbb{L} + 1}, \qquad \mathcal{M}_{\mathrm{st}}(\mathbb{A}_k^6 / (\mathbb{Z}/4\mathbb{Z})) = \mathbb{L}^4(\mathbb{L}^2 + \mathbb{L} + 1).
$$

Because $(\mathbb{L} + 1) \nmid \mathbb{L}^3(\mathbb{L}^2 + 2\mathbb{L} + 3)$ in $\mathbb{Z}[\mathbb{L}]$ (evaluating at $\mathbb{L} = -1$ gives $0 = -2$), the stringy motive $M_{\mathrm{st}}(\mathbb{A}^4 / (\mathbb{Z}/4\mathbb{Z}))$ is not a polynomial in $\mathbb{L}$, so $\mathbb{A}^4 / (\mathbb{Z}/4\mathbb{Z})$ has no crepant resolution even though $S_{V_4}^{(1)} = 2 = p$.

---

## 4. Complete Mathematical Proof

### Step 1: Digit-Swap Monotonicity (`S_block_step_le`, `S_rep_antitone`)

For any $m \ge 0$, define the involution $\sigma_m : \mathbb{N} \to \mathbb{N}$ that swaps base $p$ digits $i_m \leftrightarrow i_{m+1}$ while fixing all other digits. If $i_m < i_{m+1}$, then

$$
\sigma_m(i) - i = -(i_{m+1} - i_m)(p - 1) p^m < 0 \implies \sigma_m(i) < i.
$$

Thus every $i < d$ with $i_{m+1} > i_m$ is mapped injectively to $j = \sigma_m(i) < i < d$ with $j_m - j_{m+1} = i_{m+1} - i_m > 0$. Hence $\sum_{i < d} (i_{m+1} - i_m)_+ \le \sum_{i < d} (i_m - i_{m+1})_+$, proving $S_d^{(m+1)} \le S_d^{(m)}$. Summing over blocks gives $S_V^{(0)} \ge S_V^{(1)} \ge \dots \ge S_V^{(n-1)}$.

### Step 2: Top-Digit Triangular Bound (`S_block_top_le_tri`)

For $1 \le d \le p^k$, write $d = q p^{k-1} + r$ with $0 \le r < p^{k-1}$ and $B := p^{k-1}$. Direct counting gives $2 S_d^{(k-1)} = B q(q - 1) + 2 q r$. Therefore

$$
d(d - 1) - 2 B S_d^{(k-1)} = q B (B - 1) + r(r - 1) \ge 0,
$$

so $2 p^{k-1} S_d^{(k-1)} \le d(d - 1)$.

### Step 3: Distinct Residues and Fundamental Lower Bound on $p^k v_V(\mathbf{u})$ (`N_val_mod_injective`, `pk_mul_v_rep_ge`)

For a connected $H_k$-cover with valid upper jumps $\mathbf{u} = (u_0, \dots, u_{k-1})$, the lower ramification jumps satisfy $j_0 = u_0$ and $j_{m+1} = j_m + p^{m+1}(u_{m+1} - u_m)$, hence $j_m \equiv u_0 \not\equiv 0 \pmod{p}$ and the telescoping identity

$$
\sum_{m=0}^{k-1} p^{k-1-m} j_m = \sum_{r=0}^{k-1} p^r u_r
$$

holds by a two-line induction on $k$. For an indecomposable $H_k$-block $V_d$ ($d \le p^k$),

$$
v_{V_d}(\mathbf{u}) = \sum_{i=0}^{d-1} \left\lceil \frac{N_i}{p^k} \right\rceil, \qquad N_i := \sum_{m=0}^{k-1} i_m p^{k-1-m} j_m.
$$

Writing $p^k \lceil N_i / p^k \rceil = N_i + r_i$ with $r_i \in \{0, \dots, p^k - 1\}$, we check that $i \mapsto N_i \bmod p^k$ is injective on $0 \le i < p^k$: if $N_a \equiv N_b \pmod{p^k}$, downward induction on $m = k-1, \dots, 0$ shows $p \mid (a_m - b_m) j_m$, and since $p$ is prime and $p \nmid j_m$, $a_m = b_m$. Hence the $d$ remainders $r_i$ ($0 \le i < d$) are pairwise distinct natural numbers, so $\sum_{i=0}^{d-1} r_i \ge \sum_{t=0}^{d-1} t = \frac{d(d-1)}{2} \ge p^{k-1} S_d^{(k-1)}$. Combining with Step 1 and the telescoping identity yields

$$
p^k v_{V_d}(\mathbf{u}) = \sum_{m=0}^{k-1} S_d^{(m)} p^{k-1-m} j_m + \sum_{i=0}^{d-1} r_i \ge S_d^{(k-1)} \left( \sum_{r=0}^{k-1} p^r u_r + p^{k-1} \right).
$$

Summing over all blocks gives the same inequality for $V$.

### Step 4: Higher-Step Bound for $k \ge 2$ (`higher_step_F_pos`, `connected_higher_step_bound`)

Set $s_r := u_r \bmod p$. Since $u_{r+1} \ge p u_r$, we have $s_{r+1} \le u_{r+1} - p u_r$, so $p u_r + s_{r+1} \le u_{r+1}$. Also $p \cdot \dim \Delta_{H_k, \mathbf{u}} = \sum_{r=0}^{k-1} ((p-1) u_r + s_r)$. Define

$$
F_k(\mathbf{u}) := p \sum_{r=0}^{k-1} p^r u_r - p^{k-1} \sum_{r=0}^{k-1} ((p-1) u_r + s_r).
$$

For $k = 2$: $F_2 = p\big((u_0 - s_0) + u_0 + (u_1 - p u_0 - s_1)\big) \ge p u_0 > 0$. For the inductive step $m \to m + 1$ ($m \ge 2$): since $u_r \le u_{m-1}$ for all $r < m$,

$$
(p - 1) p \sum_{r=0}^{m-1} p^r u_r \le p (p^m - 1) u_{m-1} < p^{m+1} u_{m-1} \le p^m (u_m - s_m),
$$

which gives $F_{m+1} > p F_m > 0$. Therefore, whenever $S_V^{(k-1)} \ge p$ and $k \ge 2$:

$$
p^k (\dim \Delta_{H_k, \mathbf{u}} + 1) = p^{k-1} \sum_{r=0}^{k-1}((p-1)u_r + s_r) + p^k < p \sum_{r=0}^{k-1} p^r u_r + p^k \le p^k v_V(\mathbf{u}),
$$

and since both sides are integer multiples of $p^k$, $v_V(\mathbf{u}) \ge \dim \Delta_{H_k, \mathbf{u}} + 2$.

### Step 5: Step-One Trichotomy (`k = 1`) and Subgroup Restriction (`S_rep_restrictBlocks`, `main_discrepancy_trichotomy`)

Restricting $V_d$ to $H_k = p^{n-k} G$ splits $V_d$ into $p^{n-k}$ Jordan blocks (sizes $\lfloor d / p^{n-k} \rfloor + 1$ and $\lfloor d / p^{n-k} \rfloor$) satisfying $S_{V, H_k}^{(m)} = S_V^{(n - k + m)}$, and in particular $S_{V, H_k}^{(k-1)} = S_V^{(n-1)}$. For $k = 1$:

- At $u_0 = p q + (p - 1)$: $v_{V, H_1}(u_0) = S_V^{(n-1)}(q + 1)$ and $\dim \Delta_{H_1, u_0} = (p - 1)(q + 1)$. This gives divergence when $S_V^{(n-1)} < p$, and exact attainment $v = \dim + 1$ at $q = 0$ when $S_V^{(n-1)} = p$.
- From Step 3 at $k = 1$, $p v_{V, H_1}(u_0) \ge S_V^{(n-1)}(u_0 + 1)$, while $p \dim \Delta_{H_1, u_0} = (p - 1) u_0 + s_0 < p(u_0 + 1)$, yielding $v \ge \dim + 1$ when $S_V^{(n-1)} \ge p$ and $v \ge \dim + 2$ when $S_V^{(n-1)} > p$.

Combining Steps 1–5 proves Theorems 1, 2, and 3 in full generality.

---

## 5. Formalization & Independent Verification Summary

- **Lean 4 File:** `TannoCrepantNecessary.lean` (1,957 lines, standalone pure Lean `4.36.0`, `Init`-only, zero external imports, zero incomplete proofs, zero custom axioms, zero warnings).
- **Verification Script:** `verify_all.py` (portable stdlib-only Python 3; passes hygiene, Lean compilation + axiom audit, and independent numerical/algebraic verification).

### Axiom Audit of Exported Theorems (`lean.exe` v4.36.0, exit 0, 0 warnings)

| Exported Theorem | Axioms |
| :--- | :--- |
| `WildMcKayTanno.S_block_step_le` | `[propext, Quot.sound]` |
| `WildMcKayTanno.S_rep_antitone` | `[propext, Quot.sound]` |
| `WildMcKayTanno.S_block_top_le_tri` | `[propext, Quot.sound]` |
| `WildMcKayTanno.N_val_mod_injective` | `[propext, Classical.choice, Quot.sound]` |
| `WildMcKayTanno.pk_mul_v_rep_ge` | `[propext, Classical.choice, Quot.sound]` |
| `WildMcKayTanno.connected_higher_step_bound` | `[propext, Classical.choice, Quot.sound]` |
| `WildMcKayTanno.step_one_divergence` | `[propext, Quot.sound]` |
| `WildMcKayTanno.step_one_canonical_bound` | `[propext, Classical.choice, Quot.sound]` |
| `WildMcKayTanno.step_one_canonical_exact` | `[propext, Quot.sound]` |
| `WildMcKayTanno.step_one_terminal_bound` | `[propext, Classical.choice, Quot.sound]` |
| `WildMcKayTanno.main_discrepancy_trichotomy` | `[propext, Classical.choice, Quot.sound]` |
| `WildMcKayTanno.crepant_resolution_necessary_condition` | `[propext, Classical.choice, Quot.sound]` |
| `WildMcKayTanno.tanno_convergence_collapse` | `[propext, Quot.sound]` |
| `WildMcKayTanno.z4_same_tanno_invariants` | `[]` |
| `WildMcKayTanno.z4_V4_not_polynomial_motive` | `[propext, Quot.sound]` |
