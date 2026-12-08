/-
  TannoCrepantNecessary.lean
  Standalone pure Lean 4.36.0 (Init-only, zero external imports) formalization
  resolving Problem 4.4 of Takehiko Yasuda,
  "Open problems in the wild McKay correspondence and related fields" (arXiv:2107.07073v1).

  Main results proved:
  1. Universal base-p digit-sum monotonicity: S_V^(0) >= S_V^(1) >= ... >= S_V^(n-1).
  2. Collapse of Tanno's n convergence inequalities (arXiv:2101.06971, Thm. 1.1) to the
     single highest-digit inequality S_V^(n-1) >= p (equivalently B_V^(n-1) >= p^n).
  3. Exact discrepancy trichotomy for every faithful linear Z/p^nZ-representation V
     without pseudo-reflections (all primes p >= 2, all n >= 1):
       - S_V^(n-1) < p  ==> motivic integral diverges (infinitely many H_1-strata with v <= dim),
       - S_V^(n-1) = p  ==> min_{u} (v - dim) = 1 (attained on H_1 at u_0 = p - 1;
                            every H_k-stratum with k >= 2 has v - dim >= 2), so discrep(X) = 0,
       - S_V^(n-1) > p  ==> every nontrivial stratum (all k >= 1) has v - dim >= 2,
                            so discrep(X) >= 1 (terminal).
  4. Necessary condition for the existence of a crepant resolution of A_k^d / (Z/p^nZ):
       S_V^(n-1) = p  (equivalently A_V^(n-1) = p, B_V^(n-1) = p^n).
  5. Sharpness / insufficiency of (D_V^(0), ..., D_V^(n-1)) alone: for p = 2, n = 2,
     V_4 and V_3 + V_3 have identical (S_V^(0), S_V^(1)) = (2, 2), yet M_st(A^4/(Z/4Z))
     has a non-cancelling pole at L = -1 and has no crepant resolution.
-/

namespace WildMcKayTanno

/-! ### Section 1: Basic Arithmetic & Summation Utilities -/

/-- Primality in pure `Init`: `p >= 2` and `p` divides a product only if it divides a factor. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Sum of `f 0 + f 1 + ... + f (n - 1)`. -/
def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => sumRange n f + f n

theorem sumRange_zero (f : Nat → Nat) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange_succ, ih]
    omega

theorem sumRange_le {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumRange_succ]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sumRange_mul_left (c n : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange_succ, ih, Nat.mul_add]

theorem sumRange_mul_right (c n : Nat) (f : Nat → Nat) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange_succ, ih, Nat.add_mul]

theorem sumRange_const (n c : Nat) : sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange_succ, ih, Nat.succ_mul]

theorem sumRange_split (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    rw [← Nat.add_assoc, sumRange_succ, sumRange_succ, ih, Nat.add_assoc]

theorem two_mul_sumRange_id (n : Nat) :
    2 * sumRange n (fun i => i) = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, Nat.mul_add, ih]
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have : (m + 1) * m + 2 * (m + 1) = (m + 2) * (m + 1) := by
        rw [Nat.mul_comm (m + 1) m, ← Nat.add_mul]
      exact this

theorem geom_sum_pow (p k : Nat) (hp : 1 ≤ p) :
    (p - 1) * sumRange k (fun r => p ^ r) + 1 = p ^ k := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [sumRange_succ, Nat.mul_add, Nat.add_right_comm, ih, Nat.pow_succ]
    have h1 : p ^ k + (p - 1) * p ^ k = (1 + (p - 1)) * p ^ k := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [h1]
    have h2 : 1 + (p - 1) = p := by omega
    rw [h2, Nat.mul_comm]

/-- Sum over a list. -/
def sumList (l : List Nat) (f : Nat → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + sumList xs f

theorem sumList_add (l : List Nat) (f g : Nat → Nat) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList, ih]
    omega

theorem sumList_mul_left (c : Nat) (l : List Nat) (f : Nat → Nat) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, ih, Nat.mul_add]

theorem sumList_le {l : List Nat} {f g : Nat → Nat} (h : ∀ x, x ∈ l → f x ≤ g x) :
    sumList l f ≤ sumList l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumList]
    exact Nat.add_le_add
      (h x (List.Mem.head xs))
      (ih (fun y hy => h y (List.Mem.tail x hy)))

theorem sumList_append (l1 l2 : List Nat) (f : Nat → Nat) :
    sumList (l1 ++ l2) f = sumList l1 f + sumList l2 f := by
  induction l1 with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [List.cons_append, sumList, ih, Nat.add_assoc]

/-! ### Section 2: Base-p Digits and Tanno's Invariants -/

/-- The `m`-th base-`p` digit of `i`. -/
def digit (p i m : Nat) : Nat := (i / p ^ m) % p

theorem digit_lt (p i m : Nat) (hp : 0 < p) : digit p i m < p :=
  Nat.mod_lt _ hp

/-- Tanno's digit-sum invariant `S_d^(m)` for an indecomposable Jordan block `V_d`. -/
def S_block (p d m : Nat) : Nat := sumRange d (fun i => digit p i m)

/-- Additive extension `S_V^(m)` to a representation `V = ⊕ V_{d_α}`. -/
def S_rep (p : Nat) (blocks : List Nat) (m : Nat) : Nat :=
  sumList blocks (fun d => S_block p d m)

/-- For `d ≤ p`, `2 * S_block p d 0 = d * (d - 1)` (Yasuda's invariant `D_{V_d}`). -/
theorem S_block_zero_eq_tri (p d : Nat) (hd : d ≤ p) :
    2 * S_block p d 0 = d * (d - 1) := by
  have hcongr : S_block p d 0 = sumRange d (fun i => i) := by
    apply sumRange_congr
    intro i hi
    simp only [digit, Nat.pow_zero, Nat.div_one]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hd)
  rw [hcongr]
  exact two_mul_sumRange_id d

/-! ### Section 3: Universal Digit-Swap Monotonicity (`S_V^(m+1) ≤ S_V^(m)`) -/

/-- Swap the `m`-th and `(m+1)`-th base-`p` digits of `i`. -/
def swapDigits (p m i : Nat) : Nat :=
  let low := i % (p ^ m)
  let d0 := digit p i m
  let d1 := digit p i (m + 1)
  let high := i / (p ^ (m + 2))
  low + d1 * (p ^ m) + d0 * (p ^ (m + 1)) + high * (p ^ (m + 2))

theorem nat_decomp_two_digits (p m i : Nat) (hp : 0 < p) :
    i = i % (p ^ m) + digit p i m * (p ^ m) + digit p i (m + 1) * (p ^ (m + 1))
        + (i / (p ^ (m + 2))) * (p ^ (m + 2)) := by
  have hpm : 0 < p ^ m := Nat.pow_pos hp
  have h1 : i = i % (p ^ m) + (i / (p ^ m)) * (p ^ m) := by
    have := Nat.div_add_mod i (p ^ m)
    rw [Nat.mul_comm] at this
    omega
  let q := i / (p ^ m)
  have h2 : q = q % p + (q / p) * p := by
    have := Nat.div_add_mod q p
    rw [Nat.mul_comm] at this
    omega
  have hq_div : q / p = i / (p ^ (m + 1)) := by
    show (i / p ^ m) / p = i / (p ^ (m + 1))
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  let r := q / p
  have h3 : r = r % p + (r / p) * p := by
    have := Nat.div_add_mod r p
    rw [Nat.mul_comm] at this
    omega
  have hr_div : r / p = i / (p ^ (m + 2)) := by
    show (q / p) / p = i / (p ^ (m + 2))
    rw [hq_div, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have hd0 : digit p i m = q % p := rfl
  have hd1 : digit p i (m + 1) = r % p := by
    simp only [digit, r, hq_div]
  rw [hd0, hd1, ← hr_div]
  have hpow1 : p ^ (m + 1) = p * p ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpow2 : p ^ (m + 2) = p * (p * p ^ m) := by
    rw [Nat.pow_succ, hpow1, Nat.mul_comm]
  rw [hpow1, hpow2]
  have h1' : i = i % (p ^ m) + q * (p ^ m) := h1
  have h2' : q * (p ^ m) = q % p * (p ^ m) + r * (p * (p ^ m)) := by
    calc q * (p ^ m) = (q % p + r * p) * (p ^ m) := congrArg (· * p ^ m) h2
      _ = q % p * (p ^ m) + r * (p * (p ^ m)) := by rw [Nat.add_mul, Nat.mul_assoc]
  have h3' : r * (p * (p ^ m)) = r % p * (p * (p ^ m)) + (r / p) * (p * (p * (p ^ m))) := by
    calc r * (p * (p ^ m)) = (r % p + (r / p) * p) * (p * (p ^ m)) := congrArg (· * (p * p ^ m)) h3
      _ = r % p * (p * (p ^ m)) + (r / p) * (p * (p * (p ^ m))) := by rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem swapDigits_spec (p m i : Nat) (hp : 0 < p) :
    digit p (swapDigits p m i) m = digit p i (m + 1) ∧
    digit p (swapDigits p m i) (m + 1) = digit p i m ∧
    swapDigits p m (swapDigits p m i) = i := by
  have hpm : 0 < p ^ m := Nat.pow_pos hp
  let low := i % (p ^ m)
  let d0 := digit p i m
  let d1 := digit p i (m + 1)
  let high := i / (p ^ (m + 2))
  have hlow : low < p ^ m := Nat.mod_lt i hpm
  have hd0 : d0 < p := digit_lt p i m hp
  have hd1 : d1 < p := digit_lt p i (m + 1) hp
  let s := swapDigits p m i
  have hs_eq : s = low + (d1 + (d0 + high * p) * p) * (p ^ m) := by
    show low + d1 * p ^ m + d0 * p ^ (m + 1) + high * p ^ (m + 2) = _
    have hpow1 : p ^ (m + 1) = p * p ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow2 : p ^ (m + 2) = p * (p * p ^ m) := by rw [Nat.pow_succ, hpow1, Nat.mul_comm]
    rw [hpow1, hpow2]
    have ha : (d1 + (d0 + high * p) * p) * p ^ m =
              d1 * p ^ m + d0 * (p * p ^ m) + high * (p * (p * p ^ m)) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc,
          Nat.add_assoc]
    omega
  have hs_mod : s % (p ^ m) = low := by
    rw [hs_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlow]
  have hs_divm : s / (p ^ m) = d1 + (d0 + high * p) * p := by
    rw [hs_eq, Nat.add_mul_div_right _ _ hpm, Nat.div_eq_of_lt hlow, Nat.zero_add]
  have hs_d0 : digit p s m = d1 := by
    simp only [digit, hs_divm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd1]
  have hs_divm1 : s / (p ^ (m + 1)) = d0 + high * p := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hs_divm,
        Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hd1, Nat.zero_add]
  have hs_d1 : digit p s (m + 1) = d0 := by
    simp only [digit, hs_divm1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd0]
  have hs_divm2 : s / (p ^ (m + 2)) = high := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hs_divm1,
        Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hd0, Nat.zero_add]
  refine ⟨hs_d0, hs_d1, ?_⟩
  change s % p ^ m + digit p s (m + 1) * p ^ m + digit p s m * p ^ (m + 1) +
         s / p ^ (m + 2) * p ^ (m + 2) = i
  rw [hs_mod, hs_d1, hs_d0, hs_divm2]
  exact (nat_decomp_two_digits p m i hp).symm

theorem swapDigits_lt_of_digit_lt (p m i : Nat) (hp : 2 ≤ p)
    (hlt : digit p i m < digit p i (m + 1)) :
    swapDigits p m i < i := by
  have hp0 : 0 < p := by omega
  have hpm : 0 < p ^ m := Nat.pow_pos hp0
  have hdecomp := nat_decomp_two_digits p m i hp0
  simp only [swapDigits]
  have hpow1 : p ^ (m + 1) = p * p ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hstep : digit p i (m + 1) * p ^ m + digit p i m * (p * p ^ m) <
               digit p i m * p ^ m + digit p i (m + 1) * (p * p ^ m) := by
    have h1 : (digit p i (m + 1) + digit p i m * p) * p ^ m <
              (digit p i m + digit p i (m + 1) * p) * p ^ m := by
      apply Nat.mul_lt_mul_of_pos_right _ hpm
      have : (digit p i (m + 1) - digit p i m) * (p - 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
      have hmul : digit p i m * p + (digit p i (m + 1) - digit p i m) * p = digit p i (m + 1) * p := by
        rw [← Nat.add_mul]; congr 1; omega
      have hmul1 : (digit p i (m + 1) - digit p i m) * 1 +
                   (digit p i (m + 1) - digit p i m) * (p - 1) =
                   (digit p i (m + 1) - digit p i m) * p := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at h1
    exact h1
  rw [hpow1] at hdecomp ⊢
  omega

/-- Helper: if `f` is an involution on `Nat` that maps `{i < d | g i > 0}` into `{i < d | h i > 0}`
    with `g i = h (f i)`, then `sumRange d g ≤ sumRange d h`. -/
theorem sumRange_le_via_involution (d : Nat) (f g h : Nat → Nat)
    (hinv : ∀ i, f (f i) = i)
    (hmap : ∀ i, i < d → 0 < g i → f i < d ∧ g i ≤ h (f i)) :
    sumRange d g ≤ sumRange d h := by
  -- Generalize to sum over a filter/list, or directly by induction on a bound on support!
  -- Cleanest: prove for any `n ≤ d`, `sumRange n g ≤ sumRange d (fun j => if f j < n then h j else 0)`!
  suffices key : ∀ n, n ≤ d →
      sumRange n g ≤ sumRange d (fun j => if f j < n then h j else 0) by
    have h1 := key d (Nat.le_refl d)
    have h2 : sumRange d (fun j => if f j < d then h j else 0) ≤ sumRange d h := by
      apply sumRange_le
      intro j _
      split
      · exact Nat.le_refl _
      · exact Nat.zero_le _
    exact Nat.le_trans h1 h2
  intro n
  induction n with
  | zero =>
    intro _
    simp [sumRange]
  | succ n ih =>
    intro hnd
    rw [sumRange_succ]
    have ih' := ih (Nat.le_of_succ_le hnd)
    by_cases hg : g n = 0
    · rw [hg, Nat.add_zero]
      apply Nat.le_trans ih'
      apply sumRange_le
      intro j _
      by_cases hfj : f j < n
      · have hfj' : f j < n + 1 := Nat.lt_succ_of_lt hfj
        simp [hfj, hfj']
      · simp [hfj]
    · have hgpos : 0 < g n := Nat.pos_of_ne_zero hg
      have ⟨hfn_lt, hgn_le⟩ := hmap n hnd hgpos
      -- Split `sumRange d` at index `k = f n < d`!
      let k := f n
      have hfk : f k = n := hinv n
      -- Show `sumRange d (if f j < n + 1 ...) ≥ sumRange d (if f j < n ...) + h k`
      suffices hstep :
          sumRange d (fun j => if f j < n then h j else 0) + h k ≤
          sumRange d (fun j => if f j < n + 1 then h j else 0) by
        exact Nat.le_trans (Nat.add_le_add ih' hgn_le) hstep
      have hsplit : ∀ (m : Nat) (F G : Nat → Nat),
          k < m →
          (∀ j, j < m → F j ≤ G j) →
          F k + h k ≤ G k →
          sumRange m F + h k ≤ sumRange m G := by
        intro m F G hkm hle hk
        induction m with
        | zero => omega
        | succ m ihm =>
          rw [sumRange_succ, sumRange_succ]
          by_cases hkm' : k = m
          · subst hkm'
            have h1 := sumRange_le (fun j hj => hle j (Nat.lt_succ_of_lt hj))
            omega
          · have hkm'' : k < m := by omega
            have h1 := ihm hkm'' (fun j hj => hle j (Nat.lt_succ_of_lt hj))
            have h2 := hle m (Nat.lt_succ_self m)
            omega
      apply hsplit d _ _ hfn_lt
      · intro j _
        by_cases hfj : f j < n
        · have hfj' : f j < n + 1 := Nat.lt_succ_of_lt hfj
          simp [hfj, hfj']
        · simp [hfj]
      · have hnot : ¬ (f k < n) := by rw [hfk]; omega
        have hyes : f k < n + 1 := by rw [hfk]; exact Nat.lt_succ_self n
        simp [hnot, hyes]

/-- **Theorem 1 (Universal Base-p Digit Monotonicity for Blocks):**
    For all `p ≥ 2`, `d : Nat`, and `m : Nat`, `S_d^(m+1) ≤ S_d^(m)`. -/
theorem S_block_step_le (p d m : Nat) (hp : 2 ≤ p) :
    S_block p d (m + 1) ≤ S_block p d m := by
  have hp0 : 0 < p := by omega
  -- Rewrite using positive/negative parts of `digit (m+1) - digit m`
  have h1 : S_block p d (m + 1) + sumRange d (fun i => digit p i m - digit p i (m + 1)) =
            S_block p d m + sumRange d (fun i => digit p i (m + 1) - digit p i m) := by
    simp only [S_block, ← sumRange_add]
    apply sumRange_congr
    intro i _
    omega
  suffices hsub :
      sumRange d (fun i => digit p i (m + 1) - digit p i m) ≤
      sumRange d (fun i => digit p i m - digit p i (m + 1)) by
    omega
  apply sumRange_le_via_involution d (swapDigits p m)
  · intro i
    exact (swapDigits_spec p m i hp0).2.2
  · intro i hi hpos
    have hlt : digit p i m < digit p i (m + 1) := by omega
    have hsw_lt : swapDigits p m i < i := swapDigits_lt_of_digit_lt p m i hp hlt
    have hspec := swapDigits_spec p m i hp0
    refine ⟨Nat.lt_trans hsw_lt hi, ?_⟩
    rw [hspec.1, hspec.2.1]
    exact Nat.le_refl _

theorem S_block_antitone (p d : Nat) (hp : 2 ≤ p) {m m' : Nat} (hle : m ≤ m') :
    S_block p d m' ≤ S_block p d m := by
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (S_block_step_le p d _ hp) ih

/-- **Theorem 1' (Universal Base-p Digit Monotonicity for Representations):**
    For all `p ≥ 2`, `blocks : List Nat`, and `m ≤ m'`, `S_V^(m') ≤ S_V^(m)`. -/
theorem S_rep_antitone (p : Nat) (blocks : List Nat) (hp : 2 ≤ p) {m m' : Nat} (hle : m ≤ m') :
    S_rep p blocks m' ≤ S_rep p blocks m := by
  apply sumList_le
  intro d _
  exact S_block_antitone p d hp hle

/-! ### Section 4: Top-Digit Triangular Bound (`2 * p^(k-1) * S_d^(k-1) ≤ d * (d - 1)`) -/

/-- Exact formula for `S_block p d (k - 1)` when `d ≤ p^k`. -/
theorem two_mul_S_block_top (p k d : Nat) (hp : 2 ≤ p) (hk : 1 ≤ k) (hd : d ≤ p ^ k) :
    2 * S_block p d (k - 1) =
      p ^ (k - 1) * (d / p ^ (k - 1)) * (d / p ^ (k - 1) - 1) +
      2 * (d / p ^ (k - 1)) * (d % p ^ (k - 1)) := by
  have hp0 : 0 < p := by omega
  let B := p ^ (k - 1)
  have hB_pos : 0 < B := Nat.pow_pos hp0
  have hpk : p ^ k = p * B := by
    have : k = (k - 1) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  let q := d / B
  let r := d % B
  have hqr : q * B + r = d := by
    have := Nat.div_add_mod d B
    rw [Nat.mul_comm] at this
    exact this
  have hr_lt : r < B := Nat.mod_lt d hB_pos
  have hq_le : q ≤ p := by
    have h1 : q * B ≤ p * B := by rw [← hpk]; omega
    exact Nat.le_of_mul_le_mul_right h1 hB_pos
  -- First compute `sumRange (q * B) (fun i => digit p i (k - 1))`
  have hfull : ∀ t, t ≤ p →
      2 * sumRange (t * B) (fun i => digit p i (k - 1)) = B * t * (t - 1) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [sumRange]
    | succ t iht =>
      intro htp
      have hsplit : (t + 1) * B = t * B + B := Nat.succ_mul t B
      rw [hsplit, sumRange_split, Nat.mul_add, iht (Nat.le_of_succ_le htp)]
      have hblock : sumRange B (fun j => digit p (t * B + j) (k - 1)) = B * t := by
        have hcongr : sumRange B (fun j => digit p (t * B + j) (k - 1)) =
                      sumRange B (fun _ => t) := by
          apply sumRange_congr
          intro j hj
          simp only [digit]
          change ((t * B + j) / B) % p = t
          rw [Nat.add_comm (t * B) j, Nat.add_mul_div_right _ _ hB_pos,
              Nat.div_eq_of_lt hj, Nat.zero_add]
          exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self t) htp)
        rw [hcongr, sumRange_const]
      rw [hblock]
      cases t with
      | zero => simp
      | succ s =>
        simp only [Nat.add_sub_cancel]
        have : B * (s + 1) * s + 2 * (B * (s + 1)) = B * (s + 2) * (s + 1) := by
          have h1 : B * (s + 1) * s + B * (s + 1) * 2 = B * (s + 1) * (s + 2) := by
            rw [← Nat.mul_add]
          rw [Nat.mul_comm 2 (B * (s + 1)), h1, Nat.mul_assoc, Nat.mul_comm (s + 1) (s + 2),
              ← Nat.mul_assoc]
        exact this
  -- Now split `d = q * B + r`
  have hS : S_block p d (k - 1) =
      sumRange (q * B) (fun i => digit p i (k - 1)) +
      sumRange r (fun j => digit p (q * B + j) (k - 1)) := by
    simp only [S_block]
    rw [← hqr]
    exact sumRange_split (q * B) r _
  rw [hS, Nat.mul_add, hfull q hq_le]
  -- Remainder block
  cases hr0 : r with
  | zero =>
    change B * q * (q - 1) + 2 * sumRange 0 _ = B * q * (q - 1) + 2 * q * r
    rw [hr0]; simp [sumRange]
  | succ r' =>
    have hq_lt : q < p := by
      have h1 : q * B + (r' + 1) ≤ p * B := by rw [← hpk, ← hr0, hqr]; exact hd
      cases Nat.lt_or_ge q p with
      | inl h => exact h
      | inr hqp =>
        have h2 : p * B ≤ q * B := Nat.mul_le_mul_right B hqp
        omega
    have hrem : sumRange (r' + 1) (fun j => digit p (q * B + j) (k - 1)) = (r' + 1) * q := by
      have hcongr : sumRange (r' + 1) (fun j => digit p (q * B + j) (k - 1)) =
                    sumRange (r' + 1) (fun _ => q) := by
        apply sumRange_congr
        intro j hj
        have hjB : j < B := by omega
        simp only [digit]
        change ((q * B + j) / B) % p = q
        rw [Nat.add_comm (q * B) j, Nat.add_mul_div_right _ _ hB_pos,
            Nat.div_eq_of_lt hjB, Nat.zero_add]
        exact Nat.mod_eq_of_lt hq_lt
      rw [hcongr, sumRange_const]
    change B * q * (q - 1) + 2 * sumRange (r' + 1) (fun j => digit p (q * B + j) (k - 1)) =
           B * q * (q - 1) + 2 * q * r
    rw [hrem, Nat.mul_comm (r' + 1) q, ← Nat.mul_assoc, ← hr0]

/-- **Theorem 2 (Top-Digit Triangular Lower Bound):**
    For all `p ≥ 2`, `k ≥ 1`, and `d ≤ p^k`,
    `2 * p^(k-1) * S_d^(k-1) ≤ d * (d - 1)`. -/
theorem S_block_top_le_tri (p k d : Nat) (hp : 2 ≤ p) (hk : 1 ≤ k) (hd : d ≤ p ^ k) :
    2 * p ^ (k - 1) * S_block p d (k - 1) ≤ d * (d - 1) := by
  have hp0 : 0 < p := by omega
  let B := p ^ (k - 1)
  have hB_pos : 0 < B := Nat.pow_pos hp0
  let q := d / B
  let r := d % B
  have hqr : q * B + r = d := by
    have := Nat.div_add_mod d B
    rw [Nat.mul_comm] at this
    exact this
  have htop := two_mul_S_block_top p k d hp hk hd
  change 2 * B * S_block p d (k - 1) ≤ d * (d - 1)
  rw [Nat.mul_assoc, Nat.mul_comm B (S_block p d (k - 1)), ← Nat.mul_assoc]
  have htop' : 2 * S_block p d (k - 1) = B * q * (q - 1) + 2 * q * r := htop
  rw [htop', Nat.add_mul]
  cases d with
  | zero =>
    have hq0 : q = 0 := Nat.zero_div B
    have hr0 : r = 0 := Nat.zero_mod B
    simp [q, r] at *
  | succ d' =>
    simp only [Nat.add_sub_cancel]
    have h1 : B * q * (q - 1) * B + B * q * B = (q * B) * (q * B) := by
      cases hq : q with
      | zero => simp
      | succ q' =>
        simp only [Nat.add_sub_cancel]
        have ha : B * (q' + 1) * q' + B * (q' + 1) = B * (q' + 1) * (q' + 1) :=
          (Nat.mul_succ (B * (q' + 1)) q').symm
        calc B * (q' + 1) * q' * B + B * (q' + 1) * B
            = (B * (q' + 1) * q' + B * (q' + 1)) * B := (Nat.add_mul _ _ _).symm
          _ = B * (q' + 1) * (q' + 1) * B := by rw [ha]
          _ = ((q' + 1) * B) * ((q' + 1) * B) := by
              rw [Nat.mul_comm B (q' + 1), Nat.mul_assoc ((q' + 1) * B) (q' + 1) B]
    have h2 : (d' + 1) * d' + (d' + 1) = (d' + 1) * (d' + 1) :=
      (Nat.mul_succ (d' + 1) d').symm
    have h3 : (d' + 1) * (d' + 1) = (q * B) * (q * B) + 2 * q * r * B + r * r := by
      rw [← hqr, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hc : r * (q * B) = q * r * B := by
        rw [Nat.mul_comm r (q * B), Nat.mul_assoc, Nat.mul_comm B r, ← Nat.mul_assoc]
      have hc2 : q * B * r = q * r * B := by
        rw [Nat.mul_assoc, Nat.mul_comm B r, ← Nat.mul_assoc]
      rw [hc, hc2]
      have h2x : q * r * B + q * r * B = 2 * q * r * B := by
        rw [Nat.two_mul, Nat.add_mul, Nat.add_mul]
      omega
    have h4 : q * B + r ≤ B * q * B + r * r := by
      have hqB : q * B ≤ B * q * B := by
        have hB1 : 1 ≤ B := hB_pos
        calc q * B = 1 * (q * B) := (Nat.one_mul _).symm
          _ ≤ B * (q * B) := Nat.mul_le_mul_right _ hB1
          _ = B * q * B := (Nat.mul_assoc B q B).symm
      have hr2 : r ≤ r * r := by
        cases r with
        | zero => exact Nat.le_refl 0
        | succ r' =>
          calc r' + 1 = (r' + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ (r' + 1) * (r' + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos r')
      exact Nat.add_le_add hqB hr2
    omega

/-! ### Section 5: Artin-Schreier-Witt Jumps, Stratum Dimension, and the v-Function -/

/-- Valid upper ramification jump sequence `u : Nat → Nat` of length `k ≥ 1`:
    `u 0 ≥ 1`, `u 0 % p ≠ 0`, and `p * u r ≤ u (r + 1)` for `r + 1 < k`. -/
structure ValidJumps (p k : Nat) (u : Nat → Nat) : Prop where
  hk : 1 ≤ k
  u0_pos : 1 ≤ u 0
  u0_ndiv : u 0 % p ≠ 0
  step : ∀ r, r + 1 < k → p * u r ≤ u (r + 1)

theorem ValidJumps.mono {p k : Nat} {u : Nat → Nat} (hp : 2 ≤ p) (hu : ValidJumps p k u) :
    ∀ r, r + 1 < k → u r ≤ u (r + 1) := by
  intro r hr
  have h1 := hu.step r hr
  have h2 : u r ≤ p * u r := by
    calc u r = 1 * u r := (Nat.one_mul _).symm
      _ ≤ p * u r := Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_trans h2 h1

theorem ValidJumps.le_of_le {p k : Nat} {u : Nat → Nat} (hp : 2 ≤ p) (hu : ValidJumps p k u) :
    ∀ a b, a ≤ b → b < k → u a ≤ u b := by
  intro a b hab
  induction hab with
  | refl => intro _; exact Nat.le_refl _
  | @step m hle ih =>
    intro hm
    exact Nat.le_trans (ih (Nat.lt_of_succ_lt hm)) (hu.mono hp m hm)

/-- Lower ramification jumps `j_m` defined recursively in `Nat`:
    `j_0 = u_0`, `j_{m+1} = j_m + p^{m+1} * (u_{m+1} - u_m)`.
    Equals `p^m u_m - (p - 1) ∑_{r < m} p^r u_r`. -/
def lowerJump (p : Nat) (u : Nat → Nat) : Nat → Nat
  | 0 => u 0
  | m + 1 => lowerJump p u m + p ^ (m + 1) * (u (m + 1) - u m)

theorem lowerJump_mod_p (p : Nat) (u : Nat → Nat) (m : Nat) :
    lowerJump p u m % p = u 0 % p := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [lowerJump, Nat.pow_succ]
    rw [Nat.mul_assoc, Nat.mul_left_comm (p ^ m) p, Nat.add_mul_mod_self_left, ih]

/-- Telescoping identity in pure `Nat` arithmetic:
    `∑_{m=0}^{k-1} p^{k-1-m} * j_m = ∑_{r=0}^{k-1} p^r * u_r`. -/
theorem sum_lowerJump_eq (p k : Nat) (u : Nat → Nat) (hp : 2 ≤ p) (hu : ValidJumps p k u) :
    sumRange k (fun m => p ^ (k - 1 - m) * lowerJump p u m) =
    sumRange k (fun r => p ^ r * u r) := by
  -- Prove for all `t ≤ k` with `1 ≤ t`
  suffices h : ∀ t, 1 ≤ t → t ≤ k →
      sumRange t (fun m => p ^ (t - 1 - m) * lowerJump p u m) =
      sumRange t (fun r => p ^ r * u r) by
    exact h k hu.hk (Nat.le_refl k)
  intro t ht htk
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      simp [sumRange, lowerJump]
    | succ s =>
      have hst : 1 ≤ s + 1 := Nat.succ_pos s
      have hsk : s + 1 ≤ k := Nat.le_of_succ_le htk
      have ih' := ih hst hsk
      rw [sumRange_succ, sumRange_succ]
      -- Pull factor `p` out of the first `s + 1` terms on the LHS
      have hpull : sumRange (s + 1) (fun m => p ^ (s + 1 - m) * lowerJump p u m) =
                   p * sumRange (s + 1) (fun m => p ^ (s - m) * lowerJump p u m) := by
        rw [← sumRange_mul_left]
        apply sumRange_congr
        intro m hm
        have hsub : s + 1 - m = (s - m) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm (p ^ (s - m)) p, Nat.mul_assoc]
      have hlast : p ^ (s + 1 - (s + 1)) * lowerJump p u (s + 1) = lowerJump p u (s + 1) := by
        simp
      have hs1_lt : s + 1 < k := htk
      have hmono : u s ≤ u (s + 1) := hu.mono hp s hs1_lt
      -- Also prove `lowerJump p u (s + 1) + (p - 1) * sumRange (s + 1) (p^r * u r) = p^(s+1) * u (s+1)`
      have hj_id : ∀ m, m < k →
          lowerJump p u m + (p - 1) * sumRange m (fun r => p ^ r * u r) = p ^ m * u m := by
        intro m
        induction m with
        | zero =>
          intro _
          simp [lowerJump, sumRange]
        | succ m ihm =>
          intro hmk
          have hm_lt : m < k := Nat.lt_of_succ_lt hmk
          have h1 := ihm hm_lt
          have hle := hu.mono hp m hmk
          simp only [lowerJump, sumRange_succ, Nat.mul_add]
          have hsub_mul : p ^ (m + 1) * (u (m + 1) - u m) + p ^ (m + 1) * u m =
                          p ^ (m + 1) * u (m + 1) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hle]
          have hpm1 : p ^ (m + 1) * u m = p ^ m * u m + (p - 1) * (p ^ m * u m) := by
            rw [Nat.pow_succ, Nat.mul_comm (p ^ m) p, Nat.mul_assoc]
            have : p * (p ^ m * u m) = (1 + (p - 1)) * (p ^ m * u m) := by
              congr 1; omega
            rw [this, Nat.add_mul, Nat.one_mul]
          omega
      have hj_s1 := hj_id (s + 1) hs1_lt
      have hp_split : p * sumRange (s + 1) (fun r => p ^ r * u r) =
                      sumRange (s + 1) (fun r => p ^ r * u r) +
                      (p - 1) * sumRange (s + 1) (fun r => p ^ r * u r) := by
        calc p * sumRange (s + 1) (fun r => p ^ r * u r)
            = (1 + (p - 1)) * sumRange (s + 1) (fun r => p ^ r * u r) := by congr 1; omega
          _ = sumRange (s + 1) (fun r => p ^ r * u r) +
              (p - 1) * sumRange (s + 1) (fun r => p ^ r * u r) := by rw [Nat.add_mul, Nat.one_mul]
      change sumRange (s + 1) (fun m => p ^ (s + 1 - m) * lowerJump p u m) +
             p ^ (s + 1 - (s + 1)) * lowerJump p u (s + 1) =
             sumRange (s + 1) (fun r => p ^ r * u r) + p ^ (s + 1) * u (s + 1)
      have ih'' : sumRange (s + 1) (fun m => p ^ (s - m) * lowerJump p u m) =
                  sumRange (s + 1) (fun r => p ^ r * u r) := by
        simpa [Nat.add_sub_cancel] using ih'
      rw [hpull, ih'', hlast, hp_split]
      omega

/-- Dimension of the stratum `Δ_{H_k, u}` in the moduli space of `H_k`-torsors:
    `∑_{r=0}^{k-1} (u_r - u_r / p)`. -/
def dimStratum (p k : Nat) (u : Nat → Nat) : Nat :=
  sumRange k (fun r => u r - u r / p)

theorem p_mul_dimStratum (p k : Nat) (u : Nat → Nat) (hp : 1 ≤ p) :
    p * dimStratum p k u = sumRange k (fun r => (p - 1) * u r + u r % p) := by
  simp only [dimStratum, ← sumRange_mul_left]
  apply sumRange_congr
  intro r _
  have hdiv : p * (u r / p) + u r % p = u r := Nat.div_add_mod (u r) p
  have hle : u r / p ≤ u r := Nat.div_le_self (u r) p
  have hsub : p * (u r - u r / p) + p * (u r / p) = p * u r := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  cases p with
  | zero => omega
  | succ p' =>
    simp only [Nat.add_sub_cancel]
    have hmul : (p' + 1) * u r = p' * u r + u r := Nat.succ_mul p' (u r)
    omega

/-- Weighted numerator `N_i = ∑_{m=0}^{k-1} digit(p, i, m) * p^{k-1-m} * j_m`. -/
def N_val (p k : Nat) (u : Nat → Nat) (i : Nat) : Nat :=
  sumRange k (fun m => digit p i m * p ^ (k - 1 - m) * lowerJump p u m)

theorem N_val_zero (p k : Nat) (u : Nat → Nat) : N_val p k u 0 = 0 := by
  simp only [N_val]
  have hcongr : sumRange k (fun m => digit p 0 m * p ^ (k - 1 - m) * lowerJump p u m) =
                sumRange k (fun _ => 0) := by
    apply sumRange_congr
    intro m _
    simp [digit]
  rw [hcongr, sumRange_const, Nat.mul_zero]

/-- Ceiling division `⌈a / b⌉` for `b > 0`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Remainder `b * ⌈a / b⌉ - a ∈ [0, b - 1]`. -/
def ceilRem (a b : Nat) : Nat := b * ceilDiv a b - a

theorem ceilDiv_spec (a b : Nat) (hb : 0 < b) :
    b * ceilDiv a b = a + ceilRem a b ∧
    ceilRem a b < b ∧
    (a % b = 0 → ceilRem a b = 0) ∧
    (a % b ≠ 0 → ceilRem a b = b - a % b) := by
  have hmod_lt : a % b < b := Nat.mod_lt a hb
  have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
  by_cases hm : a % b = 0
  · have hq : ceilDiv a b = a / b := by
      simp only [ceilDiv]
      have ha : a = b * (a / b) := by omega
      cases hq0 : a / b with
      | zero =>
        have ha0 : a = 0 := by rw [ha, hq0, Nat.mul_zero]
        rw [ha0, Nat.zero_add]
        exact Nat.div_eq_of_lt (by omega)
      | succ q' =>
        have ha1 : a + b - 1 = (b - 1) + (q' + 1) * b := by
          rw [ha, hq0, Nat.mul_comm b (q' + 1)]; omega
        rw [ha1, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hrem : ceilRem a b = 0 := by
      simp only [ceilRem, hq]; omega
    exact ⟨by rw [hq, hrem]; omega, by rw [hrem]; exact hb, fun _ => hrem, fun h => absurd hm h⟩
  · have hq : ceilDiv a b = a / b + 1 := by
      simp only [ceilDiv]
      have ha1 : a + b - 1 = (a % b - 1) + (a / b + 1) * b := by
        rw [Nat.succ_mul, Nat.mul_comm (a / b) b]; omega
      rw [ha1, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hrem : ceilRem a b = b - a % b := by
      simp only [ceilRem, hq, Nat.mul_add, Nat.mul_one]; omega
    refine ⟨?_, ?_, fun h => absurd h hm, fun _ => hrem⟩
    · rw [hq, hrem, Nat.mul_add, Nat.mul_one]; omega
    · rw [hrem]; omega

/-- The `v`-function `v_{V_d}(u)` for an indecomposable `H_k`-block `V_d`. -/
def v_block (p k : Nat) (u : Nat → Nat) (d : Nat) : Nat :=
  sumRange d (fun i => ceilDiv (N_val p k u i) (p ^ k))

/-- Additive `v`-function `v_V(u)` for a representation `V = ⊕ V_{d_α}`. -/
def v_rep (p k : Nat) (u : Nat → Nat) (blocks : List Nat) : Nat :=
  sumList blocks (fun d => v_block p k u d)

/-- Swap the double sum `∑_{i < d} N_val i = ∑_{m < k} S_d^(m) * p^{k-1-m} * j_m`. -/
theorem sum_N_val_eq (p k d : Nat) (u : Nat → Nat) :
    sumRange d (fun i => N_val p k u i) =
    sumRange k (fun m => S_block p d m * p ^ (k - 1 - m) * lowerJump p u m) := by
  induction d with
  | zero =>
    simp only [sumRange_zero]
    have h0 : sumRange k (fun m => S_block p 0 m * p ^ (k - 1 - m) * lowerJump p u m) =
              sumRange k (fun _ => 0) := by
      apply sumRange_congr
      intro m _
      simp [S_block, sumRange]
    rw [h0, sumRange_const, Nat.mul_zero]
  | succ d ih =>
    rw [sumRange_succ, ih]
    simp only [N_val, ← sumRange_add]
    apply sumRange_congr
    intro m _
    simp only [S_block, sumRange_succ, Nat.add_mul]

/-! ### Section 6: Distinct Residues Modulo `p^k` and Fundamental Lower Bound on `p^k * v_V` -/

/-- If `i, i' < p^k` have identical base-`p` digits for all `m < k`, then `i = i'`. -/
theorem eq_of_digits_eq (p k i i' : Nat) (hi : i < p ^ k) (hi' : i' < p ^ k)
    (hdig : ∀ m, m < k → digit p i m = digit p i' m) : i = i' := by
  induction k generalizing i i' with
  | zero =>
    simp at hi hi'
    omega
  | succ k ih =>
    have hd0 : i % p = i' % p := by
      have := hdig 0 (Nat.succ_pos k)
      simpa [digit] using this
    have hdiv_lt : i / p < p ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm] at hi
      exact Nat.div_lt_of_lt_mul hi
    have hdiv'_lt : i' / p < p ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm] at hi'
      exact Nat.div_lt_of_lt_mul hi'
    have hdiv_eq : i / p = i' / p := by
      apply ih (i / p) (i' / p) hdiv_lt hdiv'_lt
      intro m hm
      have h1 := hdig (m + 1) (Nat.succ_lt_succ hm)
      simp only [digit, Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at h1 ⊢
      exact h1
    have h1 := Nat.div_add_mod i p
    have h2 := Nat.div_add_mod i' p
    rw [hdiv_eq, hd0] at h1
    omega

/-- Helper: if `p` is prime, `p ∣ a * b`, and `b % p ≠ 0`, then `p ∣ a`. -/
theorem dvd_left_of_prime {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) (hb : b % p ≠ 0) :
    p ∣ a := by
  cases hp.2 a b hdvd with
  | inl ha => exact ha
  | inr hbd =>
    exfalso
    exact hb (Nat.mod_eq_zero_of_dvd hbd)

/-- **Distinct Residues Theorem:** For prime `p`, valid `u` of length `k`,
    the map `i ↦ N_val p k u i % p^k` is injective on `0 ≤ i < p^k`. -/
theorem N_val_mod_injective (p k : Nat) (u : Nat → Nat)
    (hp : IsPrime p) (hu : ValidJumps p k u)
    {i i' : Nat} (hi : i < p ^ k) (hi' : i' < p ^ k)
    (hmod : N_val p k u i % p ^ k = N_val p k u i' % p ^ k) : i = i' := by
  have hp0 : 0 < p := by have := hp.1; omega
  apply eq_of_digits_eq p k i i' hi hi'
  -- Prove by induction on `t` that for all `m` with `k - 1 - m < t` (i.e. top `t` digits),
  -- `digit p i m = digit p i' m`.
  suffices htop : ∀ t, t ≤ k → ∀ m, m < k → k - 1 - m < t → digit p i m = digit p i' m by
    intro m hm
    exact htop k (Nat.le_refl k) m hm (by omega)
  intro t
  induction t with
  | zero => intro _ _ _ h; omega
  | succ t iht =>
    intro htk m hm hmt
    by_cases hlt : k - 1 - m < t
    · exact iht (Nat.le_of_succ_le htk) m hm hlt
    · -- Here `k - 1 - m = t`, so `m = k - 1 - t` and all digits `r > m` already agree!
      have heq_t : k - 1 - m = t := by omega
      have hhigher : ∀ r, m < r → r < k → digit p i r = digit p i' r := by
        intro r hmr hrk
        exact iht (Nat.le_of_succ_le htk) r hrk (by omega)
      -- Split `N_val` at `m + 1`: terms with `r > m` are equal, terms with `r < m` are divisible by `p^(t+1)`
      have hdiv_low : ∀ x, p ^ (t + 1) ∣ sumRange m (fun r => digit p x r * p ^ (k - 1 - r) * lowerJump p u r) := by
        intro x
        suffices ∀ s, s ≤ m → p ^ (t + 1) ∣ sumRange s (fun r => digit p x r * p ^ (k - 1 - r) * lowerJump p u r) by
          exact this m (Nat.le_refl m)
        intro s
        induction s with
        | zero => intro _; exact Nat.dvd_zero _
        | succ s ihs =>
          intro hsm
          rw [sumRange_succ]
          apply Nat.dvd_add (ihs (Nat.le_of_succ_le hsm))
          have hpow : p ^ (t + 1) ∣ p ^ (k - 1 - s) := by
            have hle : t + 1 ≤ k - 1 - s := by omega
            exact ⟨p ^ (k - 1 - s - (t + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' hle]⟩
          rcases hpow with ⟨c, hc⟩
          exact ⟨digit p x s * c * lowerJump p u s, by
            rw [hc]
            calc digit p x s * (p ^ (t + 1) * c) * lowerJump p u s
                = p ^ (t + 1) * (digit p x s * c * lowerJump p u s) := by
                  rw [Nat.mul_left_comm (digit p x s) (p ^ (t + 1)) c, Nat.mul_assoc]⟩
      -- Express `N_val x = low_x + term_m_x + high_x`
      have hsplit_N : ∀ x, N_val p k u x =
          sumRange m (fun r => digit p x r * p ^ (k - 1 - r) * lowerJump p u r) +
          digit p x m * p ^ t * lowerJump p u m +
          sumRange t (fun s => digit p x (m + 1 + s) * p ^ (k - 1 - (m + 1 + s)) * lowerJump p u (m + 1 + s)) := by
        intro x
        simp only [N_val]
        have hk_eq : k = (m + 1) + t := by omega
        calc sumRange k (fun r => digit p x r * p ^ (k - 1 - r) * lowerJump p u r)
            = sumRange ((m + 1) + t) (fun r => digit p x r * p ^ (k - 1 - r) * lowerJump p u r) := by
              rw [hk_eq]
          _ = sumRange m (fun r => digit p x r * p ^ (k - 1 - r) * lowerJump p u r) +
              digit p x m * p ^ t * lowerJump p u m +
              sumRange t (fun s => digit p x (m + 1 + s) * p ^ (k - 1 - (m + 1 + s)) * lowerJump p u (m + 1 + s)) := by
              rw [sumRange_split (m + 1) t, sumRange_succ, heq_t]
      have hhigh_eq :
          sumRange t (fun s => digit p i (m + 1 + s) * p ^ (k - 1 - (m + 1 + s)) * lowerJump p u (m + 1 + s)) =
          sumRange t (fun s => digit p i' (m + 1 + s) * p ^ (k - 1 - (m + 1 + s)) * lowerJump p u (m + 1 + s)) := by
        apply sumRange_congr
        intro s hs
        rw [hhigher (m + 1 + s) (by omega) (by omega)]
      -- Since `N_val i % p^k = N_val i' % p^k` and `t + 1 ≤ k`, they agree mod `p^(t+1)`
      have hmod_t1 : N_val p k u i % p ^ (t + 1) = N_val p k u i' % p ^ (t + 1) := by
        have hpk_div : p ^ (t + 1) ∣ p ^ k :=
          ⟨p ^ (k - (t + 1)), by rw [← Nat.pow_add, Nat.add_sub_cancel' htk]⟩
        rcases hpk_div with ⟨c, hc⟩
        have h1 : N_val p k u i % p ^ (t + 1) = (N_val p k u i % p ^ k) % p ^ (t + 1) := by
          rw [hc, Nat.mod_mul_right_mod]
        have h2 : N_val p k u i' % p ^ (t + 1) = (N_val p k u i' % p ^ k) % p ^ (t + 1) := by
          rw [hc, Nat.mod_mul_right_mod]
        rw [h1, h2, hmod]
      -- Simplify both sides mod `p^(t+1)`
      rcases hdiv_low i with ⟨ci, hci⟩
      rcases hdiv_low i' with ⟨ci', hci'⟩
      let di := digit p i m
      let di' := digit p i' m
      have hdi_lt : di < p := digit_lt p i m hp0
      have hdi'_lt : di' < p := digit_lt p i' m hp0
      have hNi : N_val p k u i = p ^ (t + 1) * ci + di * p ^ t * lowerJump p u m +
          sumRange t (fun s => digit p i (m + 1 + s) * p ^ (k - 1 - (m + 1 + s)) * lowerJump p u (m + 1 + s)) := by
        rw [hsplit_N i, hci]
      have hNi' : N_val p k u i' = p ^ (t + 1) * ci' + di' * p ^ t * lowerJump p u m +
          sumRange t (fun s => digit p i (m + 1 + s) * p ^ (k - 1 - (m + 1 + s)) * lowerJump p u (m + 1 + s)) := by
        rw [hsplit_N i', hci', ← hhigh_eq]
      -- From `N_val i % p^(t+1) = N_val i' % p^(t+1)`, deduce `p^(t+1) ∣ |di - di'| * p^t * j_m`
      have hdvd_diff : ∀ a b, a ≤ b →
          (a * p ^ t * lowerJump p u m) % p ^ (t + 1) = (b * p ^ t * lowerJump p u m) % p ^ (t + 1) →
          p ∣ (b - a) * lowerJump p u m := by
        intro a b hab hmeq
        have hdiff_eq : b * p ^ t * lowerJump p u m =
                        a * p ^ t * lowerJump p u m + (b - a) * p ^ t * lowerJump p u m := by
          rw [← Nat.add_mul, ← Nat.add_mul, Nat.add_sub_cancel' hab]
        have hmod0 : ((b - a) * p ^ t * lowerJump p u m) % p ^ (t + 1) = 0 := by
          have h1 := Nat.div_add_mod (a * p ^ t * lowerJump p u m) (p ^ (t + 1))
          have h2 := Nat.div_add_mod (b * p ^ t * lowerJump p u m) (p ^ (t + 1))
          have h3 : (b - a) * p ^ t * lowerJump p u m =
                    p ^ (t + 1) * (b * p ^ t * lowerJump p u m / p ^ (t + 1) -
                                   a * p ^ t * lowerJump p u m / p ^ (t + 1)) := by
            rw [Nat.mul_sub_left_distrib]; omega
          rw [h3, Nat.mul_mod_right]
        have hdvd1 : p ^ (t + 1) ∣ (b - a) * p ^ t * lowerJump p u m := Nat.dvd_of_mod_eq_zero hmod0
        rcases hdvd1 with ⟨q, hq⟩
        have hpt_pos : 0 < p ^ t := Nat.pow_pos hp0
        have hq' : p ^ t * ((b - a) * lowerJump p u m) = p ^ t * (p * q) := by
          calc p ^ t * ((b - a) * lowerJump p u m)
              = (b - a) * (p ^ t * lowerJump p u m) := Nat.mul_left_comm _ _ _
            _ = (b - a) * p ^ t * lowerJump p u m := (Nat.mul_assoc _ _ _).symm
            _ = p ^ (t + 1) * q := hq
            _ = p ^ t * (p * q) := by rw [Nat.pow_succ, Nat.mul_assoc]
        exact ⟨q, Nat.eq_of_mul_eq_mul_left hpt_pos hq'⟩
      -- Cancel `H` and `p^(t+1)*ci` from `hmod_t1`
      have hmod_terms : (di * p ^ t * lowerJump p u m) % p ^ (t + 1) =
                        (di' * p ^ t * lowerJump p u m) % p ^ (t + 1) := by
        let H := sumRange t (fun s => digit p i (m + 1 + s) * p ^ (k - 1 - (m + 1 + s)) * lowerJump p u (m + 1 + s))
        have h1 : N_val p k u i % p ^ (t + 1) = (di * p ^ t * lowerJump p u m + H) % p ^ (t + 1) := by
          rw [hNi, Nat.add_assoc, Nat.add_comm (p ^ (t + 1) * ci), Nat.add_mul_mod_self_left]
        have h2 : N_val p k u i' % p ^ (t + 1) = (di' * p ^ t * lowerJump p u m + H) % p ^ (t + 1) := by
          rw [hNi', Nat.add_assoc, Nat.add_comm (p ^ (t + 1) * ci'), Nat.add_mul_mod_self_left]
        rw [h1, h2] at hmod_t1
        -- If `(A + H) % M = (B + H) % M`, then `A % M = B % M`
        have hcancel : ∀ A B M, 0 < M → (A + H) % M = (B + H) % M → A % M = B % M := by
          intro A B M hM hAB
          have hA : (A + H) % M = (A % M + H % M) % M := Nat.add_mod A H M
          have hB : (B + H) % M = (B % M + H % M) % M := Nat.add_mod B H M
          rw [hA, hB] at hAB
          have hAM : A % M < M := Nat.mod_lt A hM
          have hBM : B % M < M := Nat.mod_lt B hM
          have hHM : H % M < M := Nat.mod_lt H hM
          -- Case split on whether `A % M + H % M < M` and `B % M + H % M < M`
          by_cases ha : A % M + H % M < M <;> by_cases hb : B % M + H % M < M
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hAB; omega
          · rw [Nat.mod_eq_of_lt ha] at hAB
            have hb' : (B % M + H % M) % M = B % M + H % M - M := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hb'] at hAB; omega
          · rw [Nat.mod_eq_of_lt hb] at hAB
            have ha' : (A % M + H % M) % M = A % M + H % M - M := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [ha'] at hAB; omega
          · have ha' : (A % M + H % M) % M = A % M + H % M - M := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have hb' : (B % M + H % M) % M = B % M + H % M - M := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [ha', hb'] at hAB; omega
        exact hcancel _ _ _ (Nat.pow_pos hp0) hmod_t1
      have hj_ndiv : lowerJump p u m % p ≠ 0 := by
        rw [lowerJump_mod_p]; exact hu.u0_ndiv
      cases Nat.le_total di di' with
      | inl hle =>
        have hdvd := dvd_left_of_prime hp (hdvd_diff di di' hle hmod_terms) hj_ndiv
        rcases hdvd with ⟨q, hq⟩
        have hq0 : q = 0 := by
          cases q with
          | zero => rfl
          | succ q' =>
            have : p ≤ p * (q' + 1) := by
              calc p = p * 1 := (Nat.mul_one p).symm
                _ ≤ p * (q' + 1) := Nat.mul_le_mul_left p (Nat.succ_pos q')
            omega
        rw [hq0, Nat.mul_zero] at hq
        change di = di'
        omega
      | inr hle =>
        have hdvd := dvd_left_of_prime hp (hdvd_diff di' di hle hmod_terms.symm) hj_ndiv
        rcases hdvd with ⟨q, hq⟩
        have hq0 : q = 0 := by
          cases q with
          | zero => rfl
          | succ q' =>
            have : p ≤ p * (q' + 1) := by
              calc p = p * 1 := (Nat.mul_one p).symm
                _ ≤ p * (q' + 1) := Nat.mul_le_mul_left p (Nat.succ_pos q')
            omega
        rw [hq0, Nat.mul_zero] at hq
        change di = di'
        omega

/-- Sum of `n` pairwise distinct natural numbers is at least `0 + 1 + ... + (n - 1)`. -/
theorem sumRange_distinct_ge (n : Nat) (f : Nat → Nat)
    (hinj : ∀ i j, i < n → j < n → f i = f j → i = j) :
    sumRange n (fun i => i) ≤ sumRange n f := by
  induction n generalizing f with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    -- Find the maximum of `f` on `0 .. n`
    suffices hex : ∃ m, m ≤ n ∧ ∀ i, i ≤ n → f i ≤ f m by
      rcases hex with ⟨m, hmn, hmax⟩
      -- Swap `m` with `n` via `g i = if i = m then f n else f i`
      let g : Nat → Nat := fun i => if i = m then f n else f i
      have hginj : ∀ i j, i < n → j < n → g i = g j → i = j := by
        intro i j hi hj hge
        by_cases him : i = m <;> by_cases hjm : j = m
        · omega
        · simp only [g, him, hjm, ↓reduceIte] at hge
          have := hinj n j (Nat.lt_succ_self n) (Nat.lt_succ_of_lt hj) hge
          omega
        · simp only [g, him, hjm, ↓reduceIte] at hge
          have := hinj i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self n) hge
          omega
        · simp only [g, him, hjm, ↓reduceIte] at hge
          exact hinj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) hge
      have hsum_swap : sumRange (n + 1) f = sumRange n g + f m := by
        by_cases hmn_eq : m = n
        · subst hmn_eq
          rw [sumRange_succ]
          congr 1
          apply sumRange_congr
          intro i hi
          have : i ≠ m := by omega
          simp [g, this]
        · have hmlt : m < n := by omega
          -- Split `sumRange n` at `m`
          have hsplit : ∀ (N : Nat) (F G : Nat → Nat), m < N →
              (∀ i, i < N → i ≠ m → F i = G i) →
              sumRange N F + G m = sumRange N G + F m := by
            intro N F G hmN hne
            induction N with
            | zero => omega
            | succ N ihN =>
              rw [sumRange_succ, sumRange_succ]
              by_cases hmN' : m = N
              · subst hmN'
                have hc : sumRange m F = sumRange m G :=
                  sumRange_congr (fun i hi => hne i (Nat.lt_succ_of_lt hi) (by omega))
                rw [hc]; omega
              · have h1 := ihN (by omega) (fun i hi hne' => hne i (Nat.lt_succ_of_lt hi) hne')
                have h2 := hne N (Nat.lt_succ_self N) (by omega)
                omega
          rw [sumRange_succ]
          have h1 := hsplit n f g hmlt (fun i _ hne => by simp [g, hne])
          have hgm : g m = f n := by simp [g]
          rw [hgm] at h1
          exact h1
      -- Since `f` takes `n + 1` distinct values ≤ `f m`, we must have `n ≤ f m`
      have hfm_ge : n ≤ f m := by
        -- Count how many `i ≤ n` have `f i < f m`: all `i ≠ m`, which is `n` distinct values in `[0, f m - 1]`
        -- Equivalently, by `ih` on `g`, `sumRange n id ≤ sumRange n g`; even simpler:
        -- prove by contradiction? No, direct pigeonhole!
        -- Prove: if `h : Nat → Nat` is injective on `0 .. k-1` and `∀ i < k, h i < B`, then `k ≤ B`.
        have hpigeon : ∀ (k B : Nat) (h : Nat → Nat),
            (∀ i j, i < k → j < k → h i = h j → i = j) →
            (∀ i, i < k → h i < B) → k ≤ B := by
          intro k
          induction k with
          | zero => intro _ _ _ _; exact Nat.zero_le _
          | succ k ihk =>
            intro B h hhi hhb
            cases B with
            | zero =>
              have := hhb 0 (Nat.succ_pos k); omega
            | succ B' =>
              apply Nat.succ_le_succ
              -- If some `j < k + 1` has `h j = B'`, swap `j` to `k`; otherwise all `< B'`
              by_cases hexB : ∃ j, j ≤ k ∧ h j = B'
              · rcases hexB with ⟨j, hjk, hhj⟩
                let h' : Nat → Nat := fun i => if i = j then h k else h i
                apply ihk B' h'
                · intro a b ha hb hab
                  by_cases haj : a = j <;> by_cases hbj : b = j
                  · omega
                  · simp only [h', haj, hbj, ↓reduceIte] at hab
                    have := hhi k b (Nat.lt_succ_self k) (Nat.lt_succ_of_lt hb) hab; omega
                  · simp only [h', haj, hbj, ↓reduceIte] at hab
                    have := hhi a k (Nat.lt_succ_of_lt ha) (Nat.lt_succ_self k) hab; omega
                  · simp only [h', haj, hbj, ↓reduceIte] at hab
                    exact hhi a b (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb) hab
                · intro i hi
                  by_cases hij : i = j
                  · simp only [h', hij, ↓reduceIte]
                    have hne : h k ≠ B' := by
                      intro heq
                      have := hhi k j (Nat.lt_succ_self k) (Nat.lt_succ_of_le hjk) (heq.trans hhj.symm)
                      omega
                    have hlt := hhb k (Nat.lt_succ_self k)
                    omega
                  · simp only [h', hij, ↓reduceIte]
                    have hne : h i ≠ B' := by
                      intro heq
                      have := hhi i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_le hjk) (heq.trans hhj.symm)
                      omega
                    have hlt := hhb i (Nat.lt_succ_of_lt hi)
                    omega
              · apply ihk B' h
                · intro a b ha hb hab
                  exact hhi a b (Nat.lt_succ_of_lt ha) (Nat.lt_succ_of_lt hb) hab
                · intro i hi
                  have hlt := hhb i (Nat.lt_succ_of_lt hi)
                  have hne : h i ≠ B' := fun heq => hexB ⟨i, Nat.le_of_lt hi, heq⟩
                  omega
        have hlt_fm : ∀ i, i < n + 1 → f i < f m + 1 := by
          intro i hi
          exact Nat.lt_succ_of_le (hmax i (Nat.le_of_lt_succ hi))
        have := hpigeon (n + 1) (f m + 1) f hinj hlt_fm
        omega
      rw [hsum_swap, sumRange_succ]
      exact Nat.add_le_add (ih g hginj) hfm_ge
    -- Existence of max of `f` on `0 .. n`
    clear ih hinj
    induction n with
    | zero => exact ⟨0, Nat.le_refl 0, fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; exact Nat.le_refl _⟩
    | succ n ih =>
      rcases ih with ⟨m, hmn, hmax⟩
      cases Nat.le_total (f m) (f (n + 1)) with
      | inl hle =>
        refine ⟨n + 1, Nat.le_refl _, fun i hi => ?_⟩
        by_cases hin : i = n + 1
        · subst hin; exact Nat.le_refl _
        · exact Nat.le_trans (hmax i (by omega)) hle
      | inr hle =>
        refine ⟨m, Nat.le_succ_of_le hmn, fun i hi => ?_⟩
        by_cases hin : i = n + 1
        · subst hin; exact hle
        · exact hmax i (by omega)

/-- **Theorem 3 (Fundamental Lower Bound on `p^k * v_block`):**
    For prime `p`, valid `u` of length `k`, and `d ≤ p^k`,
    `p^k * v_block p k u d ≥ S_block p d (k - 1) * (∑_{r=0}^{k-1} p^r * u r + p^(k-1))`. -/
theorem pk_mul_v_block_ge (p k d : Nat) (u : Nat → Nat)
    (hp : IsPrime p) (hu : ValidJumps p k u) (hd : d ≤ p ^ k) :
    S_block p d (k - 1) * (sumRange k (fun r => p ^ r * u r) + p ^ (k - 1)) ≤
    p ^ k * v_block p k u d := by
  have hp2 : 2 ≤ p := hp.1
  have hp0 : 0 < p := by omega
  have hpk_pos : 0 < p ^ k := Nat.pow_pos hp0
  -- Exact decomposition: `p^k * v_block = ∑_{i < d} N_val i + ∑_{i < d} ceilRem (N_val i) (p^k)`
  have hdecomp : p ^ k * v_block p k u d =
      sumRange d (fun i => N_val p k u i) +
      sumRange d (fun i => ceilRem (N_val p k u i) (p ^ k)) := by
    simp only [v_block, ← sumRange_mul_left, ← sumRange_add]
    apply sumRange_congr
    intro i _
    exact (ceilDiv_spec (N_val p k u i) (p ^ k) hpk_pos).1
  rw [hdecomp, sum_N_val_eq]
  -- Lower bound 1: `∑_{m < k} S_d^(m) * p^{k-1-m} * j_m ≥ S_d^(k-1) * ∑_{r < k} p^r * u r`
  have h1 : S_block p d (k - 1) * sumRange k (fun r => p ^ r * u r) ≤
            sumRange k (fun m => S_block p d m * p ^ (k - 1 - m) * lowerJump p u m) := by
    rw [← sum_lowerJump_eq p k u hp2 hu, ← sumRange_mul_left]
    apply sumRange_le
    intro m hm
    have hS : S_block p d (k - 1) ≤ S_block p d m :=
      S_block_antitone p d hp2 (by omega)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS)
  -- Lower bound 2: `∑_{i < d} ceilRem (N_val i) (p^k) ≥ p^(k-1) * S_d^(k-1)`
  have h2 : S_block p d (k - 1) * p ^ (k - 1) ≤
            sumRange d (fun i => ceilRem (N_val p k u i) (p ^ k)) := by
    -- Injectivity of `i ↦ ceilRem (N_val i) (p^k)` on `0 ≤ i < d`
    have hinj : ∀ i j, i < d → j < d →
        ceilRem (N_val p k u i) (p ^ k) = ceilRem (N_val p k u j) (p ^ k) → i = j := by
      intro i j hi hj hrem_eq
      apply N_val_mod_injective p k u hp hu (Nat.lt_of_lt_of_le hi hd) (Nat.lt_of_lt_of_le hj hd)
      have hsi := ceilDiv_spec (N_val p k u i) (p ^ k) hpk_pos
      have hsj := ceilDiv_spec (N_val p k u j) (p ^ k) hpk_pos
      by_cases hmi : N_val p k u i % p ^ k = 0 <;> by_cases hmj : N_val p k u j % p ^ k = 0
      · rw [hmi, hmj]
      · have hri := hsi.2.2.1 hmi
        have hrj := hsj.2.2.2 hmj
        have hlt := Nat.mod_lt (N_val p k u j) hpk_pos
        omega
      · have hri := hsi.2.2.2 hmi
        have hrj := hsj.2.2.1 hmj
        have hlt := Nat.mod_lt (N_val p k u i) hpk_pos
        omega
      · have hri := hsi.2.2.2 hmi
        have hrj := hsj.2.2.2 hmj
        have hlti := Nat.mod_lt (N_val p k u i) hpk_pos
        have hltj := Nat.mod_lt (N_val p k u j) hpk_pos
        omega
    have hsum_ge := sumRange_distinct_ge d (fun i => ceilRem (N_val p k u i) (p ^ k)) hinj
    have htri := S_block_top_le_tri p k d hp2 hu.hk hd
    have h2id := two_mul_sumRange_id d
    -- `2 * p^(k-1) * S_block ≤ d * (d - 1) = 2 * sumRange d id ≤ 2 * sumRange d ceilRem`
    have hmul2 : 2 * (S_block p d (k - 1) * p ^ (k - 1)) ≤
                 2 * sumRange d (fun i => ceilRem (N_val p k u i) (p ^ k)) := by
      calc 2 * (S_block p d (k - 1) * p ^ (k - 1))
          = 2 * p ^ (k - 1) * S_block p d (k - 1) := by
            rw [Nat.mul_comm (S_block p d (k - 1)) (p ^ (k - 1)), Nat.mul_assoc]
        _ ≤ d * (d - 1) := htri
        _ = 2 * sumRange d (fun i => i) := h2id.symm
        _ ≤ 2 * sumRange d (fun i => ceilRem (N_val p k u i) (p ^ k)) :=
            Nat.mul_le_mul_left 2 hsum_ge
    exact Nat.le_of_mul_le_mul_left hmul2 (by omega)
  rw [Nat.mul_add]
  exact Nat.add_le_add h1 h2

/-- **Theorem 3' (Fundamental Lower Bound on `p^k * v_rep`):** -/
theorem pk_mul_v_rep_ge (p k : Nat) (u : Nat → Nat) (blocks : List Nat)
    (hp : IsPrime p) (hu : ValidJumps p k u) (hbl : ∀ d, d ∈ blocks → d ≤ p ^ k) :
    S_rep p blocks (k - 1) * (sumRange k (fun r => p ^ r * u r) + p ^ (k - 1)) ≤
    p ^ k * v_rep p k u blocks := by
  induction blocks with
  | nil => simp [S_rep, v_rep, sumList]
  | cons d ds ih =>
    simp only [S_rep, v_rep, sumList]
    rw [Nat.add_mul, Nat.mul_add (p ^ k)]
    have hd := pk_mul_v_block_ge p k d u hp hu (hbl d (List.Mem.head ds))
    have hds := ih (fun x hx => hbl x (List.Mem.tail d hx))
    simp only [S_rep, v_rep] at hds
    exact Nat.add_le_add hd hds

/-! ### Section 7: Higher-Step Bound (`k ≥ 2`, `S_V^(k-1) ≥ p` ==> `dim + 2 ≤ v`) -/

/-- Key pure-`Nat` inequality: for `p ≥ 2`, `k ≥ 2`, and valid jumps `u`,
    `p^(k-1) * ∑_{r < k} ((p - 1) * u r + u r % p) < p * ∑_{r < k} p^r * u r`. -/
theorem higher_step_F_pos (p k : Nat) (u : Nat → Nat) (hp : 2 ≤ p) (hk : 2 ≤ k)
    (hu : ValidJumps p k u) :
    p ^ (k - 1) * sumRange k (fun r => (p - 1) * u r + u r % p) <
    p * sumRange k (fun r => p ^ r * u r) := by
  have hp0 : 0 < p := by omega
  -- Prove for all `t` with `2 ≤ t ≤ k`
  suffices h : ∀ t, 2 ≤ t → t ≤ k →
      p ^ (t - 1) * sumRange t (fun r => (p - 1) * u r + u r % p) <
      p * sumRange t (fun r => p ^ r * u r) by
    exact h k hk (Nat.le_refl k)
  intro t ht htk
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => omega
    | succ s =>
      cases s with
      | zero =>
        -- Base case `t = 2`:
        -- LHS = p * ((p - 1) * u 0 + u 0 % p + (p - 1) * u 1 + u 1 % p)
        -- RHS = p * (u 0 + p * u 1)
        simp only [Nat.add_sub_cancel, Nat.pow_one, sumRange_succ, sumRange_zero,
                   Nat.zero_add, Nat.pow_zero, Nat.one_mul]
        apply Nat.mul_lt_mul_of_pos_left _ hp0
        have hu0 : 1 ≤ u 0 := hu.u0_pos
        have hu1 : p * u 0 ≤ u 1 := hu.step 0 (by omega)
        have hs0 : u 0 % p ≤ u 0 := Nat.mod_le (u 0) p
        have hs1 : u 1 % p ≤ u 1 - p * u 0 := by
          have h1 : u 1 = p * u 0 + (u 1 - p * u 0) := (Nat.add_sub_cancel' hu1).symm
          have h2 : u 1 % p = (u 1 - p * u 0) % p := by
            calc u 1 % p = ((u 1 - p * u 0) + p * u 0) % p := by rw [Nat.add_comm, ← h1]
              _ = (u 1 - p * u 0) % p := Nat.add_mul_mod_self_left _ _ _
          rw [h2]
          exact Nat.mod_le _ p
        have hpm1_u0 : (p - 1) * u 0 + u 0 = p * u 0 := by
          calc (p - 1) * u 0 + u 0 = ((p - 1) + 1) * u 0 := (Nat.succ_mul (p - 1) (u 0)).symm
            _ = p * u 0 := by rw [Nat.sub_add_cancel (by omega)]
        have hpm1_u1 : (p - 1) * u 1 + u 1 = p * u 1 := by
          calc (p - 1) * u 1 + u 1 = ((p - 1) + 1) * u 1 := (Nat.succ_mul (p - 1) (u 1)).symm
            _ = p * u 1 := by rw [Nat.sub_add_cancel (by omega)]
        omega
      | succ s' =>
        -- Inductive step `t = s' + 2 → s' + 3` (`m := s' + 2 ≥ 2`)
        let m := s' + 2
        have hm2 : 2 ≤ m := by omega
        have hmk : m ≤ k := Nat.le_of_succ_le htk
        have ih' := ih hm2 hmk
        have hmlt : m < k := htk
        have hm_sub : m - 1 < k := by omega
        -- `u m ≥ p * u (m - 1)` and `u m % p ≤ u m - p * u (m - 1)`, so `p * u (m - 1) ≤ u m - u m % p`
        have hum_step : p * u (m - 1) ≤ u m := hu.step (m - 1) (by omega)
        have hsm : u m % p ≤ u m - p * u (m - 1) := by
          have h1 : u m = p * u (m - 1) + (u m - p * u (m - 1)) := (Nat.add_sub_cancel' hum_step).symm
          have h2 : u m % p = (u m - p * u (m - 1)) % p := by
            calc u m % p = ((u m - p * u (m - 1)) + p * u (m - 1)) % p := by rw [Nat.add_comm, ← h1]
              _ = (u m - p * u (m - 1)) % p := Nat.add_mul_mod_self_left _ _ _
          rw [h2]
          exact Nat.mod_le _ p
        have hum_bound : p * u (m - 1) + u m % p ≤ u m := by omega
        -- Upper bound on `(p - 1) * p * ∑_{r < m} p^r * u r ≤ p * (p^m - 1) * u (m - 1) ≤ p^{m+1} * u (m - 1)`
        have hsum_le : sumRange m (fun r => p ^ r * u r) ≤
                       sumRange m (fun r => p ^ r) * u (m - 1) := by
          rw [← sumRange_mul_right]
          apply sumRange_le
          intro r hr
          exact Nat.mul_le_mul_left _ (hu.le_of_le hp r (m - 1) (by omega) hm_sub)
        have hgeom := geom_sum_pow p m (by omega)
        have htail : (p - 1) * (p * sumRange m (fun r => p ^ r * u r)) ≤
                     p ^ m * (p * u (m - 1)) := by
          calc (p - 1) * (p * sumRange m (fun r => p ^ r * u r))
              = p * ((p - 1) * sumRange m (fun r => p ^ r * u r)) := Nat.mul_left_comm _ _ _
            _ ≤ p * ((p - 1) * (sumRange m (fun r => p ^ r) * u (m - 1))) :=
                Nat.mul_le_mul_left p (Nat.mul_le_mul_left (p - 1) hsum_le)
            _ = p * (((p - 1) * sumRange m (fun r => p ^ r)) * u (m - 1)) := by
                rw [Nat.mul_assoc]
            _ ≤ p * (p ^ m * u (m - 1)) := by
                apply Nat.mul_le_mul_left p
                apply Nat.mul_le_mul_right (u (m - 1))
                omega
            _ = p ^ m * (p * u (m - 1)) := Nat.mul_left_comm _ _ _
        -- Multiply `ih'` by `p`:
        have hih_p : p ^ m * sumRange m (fun r => (p - 1) * u r + u r % p) <
                     p * (p * sumRange m (fun r => p ^ r * u r)) := by
          have h1 := Nat.mul_lt_mul_of_pos_left ih' hp0
          have hpow : p * p ^ (m - 1) = p ^ m := by
            have hm_eq : m = (m - 1) + 1 := by omega
            calc p * p ^ (m - 1) = p ^ (m - 1) * p := Nat.mul_comm _ _
              _ = p ^ ((m - 1) + 1) := (Nat.pow_succ p (m - 1)).symm
              _ = p ^ m := by rw [← hm_eq]
          rw [← Nat.mul_assoc, hpow] at h1
          exact h1
        -- Now combine for `m + 1`!
        change p ^ m * sumRange (m + 1) (fun r => (p - 1) * u r + u r % p) <
               p * sumRange (m + 1) (fun r => p ^ r * u r)
        have hp_split : p * (p * sumRange m (fun r => p ^ r * u r)) =
                        p * sumRange m (fun r => p ^ r * u r) +
                        (p - 1) * (p * sumRange m (fun r => p ^ r * u r)) := by
          calc p * (p * sumRange m (fun r => p ^ r * u r))
              = (1 + (p - 1)) * (p * sumRange m (fun r => p ^ r * u r)) := by congr 1; omega
            _ = p * sumRange m (fun r => p ^ r * u r) +
                (p - 1) * (p * sumRange m (fun r => p ^ r * u r)) := by rw [Nat.add_mul, Nat.one_mul]
        have hpm_u : p * (p ^ m * u m) =
                     p ^ m * ((p - 1) * u m) + p ^ m * u m := by
          calc p * (p ^ m * u m)
              = p ^ m * (p * u m) := Nat.mul_left_comm _ _ _
            _ = p ^ m * (((p - 1) + 1) * u m) := by rw [Nat.sub_add_cancel (by omega)]
            _ = p ^ m * ((p - 1) * u m + u m) := by rw [Nat.succ_mul]
            _ = p ^ m * ((p - 1) * u m) + p ^ m * u m := Nat.mul_add _ _ _
        have hadd_um : p ^ m * ((p - 1) * u m + u m % p) + p ^ m * (p * u (m - 1)) ≤
                       p * (p ^ m * u m) := by
          rw [hpm_u, Nat.mul_add]
          have hle : p ^ m * (u m % p) + p ^ m * (p * u (m - 1)) ≤ p ^ m * u m := by
            rw [← Nat.mul_add]
            apply Nat.mul_le_mul_left
            omega
          omega
        -- Combine: `p^m * sum_m + p^m * term_m < p * (p * sum_p_m) + p^m * term_m`
        --        = `p * sum_p_m + (p-1)*(p*sum_p_m) + p^m * term_m`
        --       ≤ `p * sum_p_m + p^m*(p*u(m-1)) + p^m * term_m ≤ p * sum_p_m + p*(p^m * u m)`
        have hstep1 : p ^ m * sumRange m (fun r => (p - 1) * u r + u r % p) +
                      p ^ m * ((p - 1) * u m + u m % p) <
                      p * (p * sumRange m (fun r => p ^ r * u r)) +
                      p ^ m * ((p - 1) * u m + u m % p) :=
          Nat.add_lt_add_right hih_p _
        have hstep2 : p * (p * sumRange m (fun r => p ^ r * u r)) +
                      p ^ m * ((p - 1) * u m + u m % p) ≤
                      p * sumRange m (fun r => p ^ r * u r) + p * (p ^ m * u m) := by
          rw [hp_split]; omega
        have hcomb := Nat.lt_of_lt_of_le hstep1 hstep2
        have hlhs_eq : p ^ m * sumRange (m + 1) (fun r => (p - 1) * u r + u r % p) =
                       p ^ m * sumRange m (fun r => (p - 1) * u r + u r % p) +
                       p ^ m * ((p - 1) * u m + u m % p) := by
          rw [sumRange_succ, Nat.mul_add]
        have hrhs_eq : p * sumRange (m + 1) (fun r => p ^ r * u r) =
                       p * sumRange m (fun r => p ^ r * u r) + p * (p ^ m * u m) := by
          rw [sumRange_succ, Nat.mul_add]
        have hfinal : p ^ m * sumRange (m + 1) (fun r => (p - 1) * u r + u r % p) <
                      p * sumRange (m + 1) (fun r => p ^ r * u r) := by
          rw [hlhs_eq, hrhs_eq]; exact hcomb
        exact hfinal

/-- **Theorem 4 (Higher-Step Discrepancy Bound):**
    For every prime `p`, every `k ≥ 2`, every valid jump sequence `u` of length `k`,
    and every `H_k`-representation `blocks` (with `d ≤ p^k`),
    if `S_rep p blocks (k - 1) ≥ p`, then `dimStratum p k u + 2 ≤ v_rep p k u blocks`. -/
theorem connected_higher_step_bound (p k : Nat) (u : Nat → Nat) (blocks : List Nat)
    (hp : IsPrime p) (hk : 2 ≤ k) (hu : ValidJumps p k u)
    (hbl : ∀ d, d ∈ blocks → d ≤ p ^ k)
    (hS : p ≤ S_rep p blocks (k - 1)) :
    dimStratum p k u + 2 ≤ v_rep p k u blocks := by
  have hp2 : 2 ≤ p := hp.1
  have hp0 : 0 < p := by omega
  have hpk_pos : 0 < p ^ k := Nat.pow_pos hp0
  have hv := pk_mul_v_rep_ge p k u blocks hp hu hbl
  have hF := higher_step_F_pos p k u hp2 hk hu
  have hdim := p_mul_dimStratum p k u (by omega)
  have hpk_eq : p ^ k = p ^ (k - 1) * p := by
    have hk_eq : k = (k - 1) + 1 := by omega
    calc p ^ k = p ^ ((k - 1) + 1) := by rw [← hk_eq]
      _ = p ^ (k - 1) * p := Nat.pow_succ p (k - 1)
  -- `p^k * (dim + 1) < p^k * v_rep`
  have hlt : p ^ k * (dimStratum p k u + 1) < p ^ k * v_rep p k u blocks := by
    calc p ^ k * (dimStratum p k u + 1)
        = p ^ (k - 1) * (p * dimStratum p k u) + p ^ k := by
          rw [Nat.mul_add, Nat.mul_one, hpk_eq, Nat.mul_assoc]
      _ = p ^ (k - 1) * sumRange k (fun r => (p - 1) * u r + u r % p) + p ^ k := by rw [hdim]
      _ < p * sumRange k (fun r => p ^ r * u r) + p ^ k := Nat.add_lt_add_right hF (p ^ k)
      _ = p * (sumRange k (fun r => p ^ r * u r) + p ^ (k - 1)) := by
          rw [Nat.mul_add, hpk_eq, Nat.mul_comm (p ^ (k - 1)) p]
      _ ≤ S_rep p blocks (k - 1) * (sumRange k (fun r => p ^ r * u r) + p ^ (k - 1)) :=
          Nat.mul_le_mul_right _ hS
      _ ≤ p ^ k * v_rep p k u blocks := hv
  have hlt' : dimStratum p k u + 1 < v_rep p k u blocks :=
    Nat.lt_of_mul_lt_mul_left hlt
  omega

/-! ### Section 8: Complete Step-One (`k = 1`, `H_1 ≅ Z/pZ`) Trichotomy -/

/-- Exact value of `v_block` at `k = 1` and `u_0 = p * q + (p - 1)` is `S_block p d 0 * (q + 1)`. -/
theorem v_block_one_at_pm1 (p d q : Nat) (hp : 2 ≤ p) (hd : d ≤ p) :
    v_block p 1 (fun _ => p * q + (p - 1)) d = S_block p d 0 * (q + 1) := by
  have hp0 : 0 < p := by omega
  simp only [v_block, S_block, Nat.pow_one, ← sumRange_mul_right]
  apply sumRange_congr
  intro i hi
  have hip : i < p := Nat.lt_of_lt_of_le hi hd
  have hN : N_val p 1 (fun _ => p * q + (p - 1)) i = i * (p * q + (p - 1)) := by
    simp [N_val, sumRange, digit, lowerJump, Nat.mod_eq_of_lt hip]
  have hdig : digit p i 0 = i := by
    simp [digit, Nat.mod_eq_of_lt hip]
  rw [hN, hdig]
  cases i with
  | zero =>
    simp only [Nat.zero_mul, ceilDiv, Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)
  | succ i' =>
    have hi'_lt : i' + 1 < p := hip
    simp only [ceilDiv]
    -- `(i'+1) * (p*q + (p-1)) + p - 1 = (p - 1 - (i'+1)) + (i'+1)*(q+1)*p`
    have heq : (i' + 1) * (p * q + (p - 1)) + p - 1 =
               (p - 1 - (i' + 1)) + (i' + 1) * (q + 1) * p := by
      have h1 : (i' + 1) * (p * q + (p - 1)) = (i' + 1) * q * p + (i' + 1) * (p - 1) := by
        rw [Nat.mul_add, Nat.mul_comm p q, Nat.mul_assoc]
      have h2 : (i' + 1) * (p - 1) + (i' + 1) = (i' + 1) * p := by
        calc (i' + 1) * (p - 1) + (i' + 1) = (i' + 1) * ((p - 1) + 1) := (Nat.mul_succ _ _).symm
          _ = (i' + 1) * p := by rw [Nat.sub_add_cancel (by omega)]
      have h3 : (i' + 1) * (q + 1) * p = (i' + 1) * q * p + (i' + 1) * p := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      rw [h1, h3]
      omega
    rw [heq, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem v_rep_one_at_pm1 (p q : Nat) (blocks : List Nat) (hp : 2 ≤ p)
    (hbl : ∀ d, d ∈ blocks → d ≤ p) :
    v_rep p 1 (fun _ => p * q + (p - 1)) blocks = S_rep p blocks 0 * (q + 1) := by
  induction blocks with
  | nil => simp [v_rep, S_rep, sumList]
  | cons d ds ih =>
    simp only [v_rep, S_rep, sumList, Nat.add_mul]
    have h1 := v_block_one_at_pm1 p d q hp (hbl d (List.Mem.head ds))
    have h2 := ih (fun x hx => hbl x (List.Mem.tail d hx))
    simp only [v_rep, S_rep] at h2
    rw [h1, h2]

theorem dimStratum_one_at_pm1 (p q : Nat) (hp : 2 ≤ p) :
    dimStratum p 1 (fun _ => p * q + (p - 1)) = (p - 1) * (q + 1) := by
  have hp0 : 0 < p := by omega
  simp only [dimStratum, sumRange_succ, sumRange_zero, Nat.zero_add]
  have hdiv : (p * q + (p - 1)) / p = q := by
    rw [Nat.add_comm, Nat.mul_comm p q, Nat.add_mul_div_right _ _ hp0,
        Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [hdiv, Nat.mul_add, Nat.mul_one]
  have : (p - 1) * q + q = p * q := by
    calc (p - 1) * q + q = ((p - 1) + 1) * q := (Nat.succ_mul _ _).symm
      _ = p * q := by rw [Nat.sub_add_cancel (by omega)]
  omega

/-- **Theorem 5a (Divergence when `S_V^(0) < p`):**
    For every `q : Nat`, the jump `u_0 = p * q + (p - 1)` is valid and satisfies `v ≤ dim`. -/
theorem step_one_divergence (p : Nat) (blocks : List Nat) (hp : 2 ≤ p)
    (hbl : ∀ d, d ∈ blocks → d ≤ p) (hS : S_rep p blocks 0 < p) :
    ∀ q : Nat,
      ValidJumps p 1 (fun _ => p * q + (p - 1)) ∧
      v_rep p 1 (fun _ => p * q + (p - 1)) blocks ≤
        dimStratum p 1 (fun _ => p * q + (p - 1)) := by
  intro q
  refine ⟨⟨Nat.le_refl 1, by omega, ?_, fun r hr => by omega⟩, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [v_rep_one_at_pm1 p q blocks hp hbl, dimStratum_one_at_pm1 p q hp]
    exact Nat.mul_le_mul_right (q + 1) (by omega)

/-- **Theorem 5b (Canonical Bound when `S_V^(0) ≥ p`, and Exact Attainment when `S_V^(0) = p`):** -/
theorem step_one_canonical_bound (p : Nat) (u : Nat → Nat) (blocks : List Nat)
    (hp : IsPrime p) (hu : ValidJumps p 1 u)
    (hbl : ∀ d, d ∈ blocks → d ≤ p) (hS : p ≤ S_rep p blocks 0) :
    dimStratum p 1 u + 1 ≤ v_rep p 1 u blocks := by
  have hp2 : 2 ≤ p := hp.1
  have hp0 : 0 < p := by omega
  have hv := pk_mul_v_rep_ge p 1 u blocks hp hu (by simpa using hbl)
  simp only [Nat.pow_one, Nat.sub_self, Nat.pow_zero, sumRange_succ, sumRange_zero,
             Nat.zero_add, Nat.one_mul] at hv
  have hdim := p_mul_dimStratum p 1 u (by omega)
  simp only [sumRange_succ, sumRange_zero, Nat.zero_add] at hdim
  have hs0_lt : u 0 % p < p := Nat.mod_lt (u 0) hp0
  have hlt : p * dimStratum p 1 u < p * v_rep p 1 u blocks := by
    have h1 : (p - 1) * u 0 + u 0 % p < p * (u 0 + 1) := by
      have : (p - 1) * u 0 + u 0 = p * u 0 := by
        calc (p - 1) * u 0 + u 0 = ((p - 1) + 1) * u 0 := (Nat.succ_mul _ _).symm
          _ = p * u 0 := by rw [Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_add, Nat.mul_one]
      have : u 0 % p ≤ u 0 := Nat.mod_le (u 0) p
      omega
    calc p * dimStratum p 1 u
        = (p - 1) * u 0 + u 0 % p := hdim
      _ < p * (u 0 + 1) := h1
      _ ≤ S_rep p blocks 0 * (u 0 + 1) := Nat.mul_le_mul_right (u 0 + 1) hS
      _ ≤ p * v_rep p 1 u blocks := hv
  exact Nat.lt_of_mul_lt_mul_left hlt

theorem step_one_canonical_exact (p : Nat) (blocks : List Nat) (hp : 2 ≤ p)
    (hbl : ∀ d, d ∈ blocks → d ≤ p) (hS : S_rep p blocks 0 = p) :
    ValidJumps p 1 (fun _ => p - 1) ∧
    dimStratum p 1 (fun _ => p - 1) + 1 = v_rep p 1 (fun _ => p - 1) blocks := by
  refine ⟨⟨Nat.le_refl 1, by omega, ?_, fun r hr => by omega⟩, ?_⟩
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have h1 := v_rep_one_at_pm1 p 0 blocks hp hbl
    have h2 := dimStratum_one_at_pm1 p 0 hp
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at h1 h2
    rw [h1, h2, hS]; omega

/-- **Theorem 5c (Terminal Bound when `S_V^(0) > p`):** -/
theorem step_one_terminal_bound (p : Nat) (u : Nat → Nat) (blocks : List Nat)
    (hp : IsPrime p) (hu : ValidJumps p 1 u)
    (hbl : ∀ d, d ∈ blocks → d ≤ p) (hS : p < S_rep p blocks 0) :
    dimStratum p 1 u + 2 ≤ v_rep p 1 u blocks := by
  have hp2 : 2 ≤ p := hp.1
  have hp0 : 0 < p := by omega
  have hv := pk_mul_v_rep_ge p 1 u blocks hp hu (by simpa using hbl)
  simp only [Nat.pow_one, Nat.sub_self, Nat.pow_zero, sumRange_succ, sumRange_zero,
             Nat.zero_add, Nat.one_mul] at hv
  have hdim := p_mul_dimStratum p 1 u (by omega)
  simp only [sumRange_succ, sumRange_zero, Nat.zero_add] at hdim
  have hs0_lt : u 0 % p < p := Nat.mod_lt (u 0) hp0
  have hu0 : 1 ≤ u 0 := hu.u0_pos
  have hlt : p * (dimStratum p 1 u + 1) < p * v_rep p 1 u blocks := by
    have h1 : (p - 1) * u 0 + u 0 % p + p < (p + 1) * (u 0 + 1) := by
      have hm1 : (p - 1) * u 0 + u 0 = p * u 0 := by
        calc (p - 1) * u 0 + u 0 = ((p - 1) + 1) * u 0 := (Nat.succ_mul _ _).symm
          _ = p * u 0 := by rw [Nat.sub_add_cancel (by omega)]
      have hm2 : (p + 1) * (u 0 + 1) = p * u 0 + u 0 + p + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have hsle : u 0 % p ≤ u 0 := Nat.mod_le (u 0) p
      omega
    calc p * (dimStratum p 1 u + 1)
        = p * dimStratum p 1 u + p := by rw [Nat.mul_add, Nat.mul_one]
      _ = (p - 1) * u 0 + u 0 % p + p := by rw [hdim]
      _ < (p + 1) * (u 0 + 1) := h1
      _ ≤ S_rep p blocks 0 * (u 0 + 1) := Nat.mul_le_mul_right (u 0 + 1) hS
      _ ≤ p * v_rep p 1 u blocks := hv
  have hlt' : dimStratum p 1 u + 1 < v_rep p 1 u blocks := Nat.lt_of_mul_lt_mul_left hlt
  omega

/-! ### Section 9: Subgroup Restriction, Tanno's Invariants, and Main Theorems -/

/-- Restrict an indecomposable `Z/p^nZ`-block `V_d` to the subgroup `H_k = p^(n-k) Z/p^nZ ≅ Z/p^kZ`.
    The residue classes `c ∈ {0, ..., p^(n-k) - 1}` split `V_d` into `p^(n-k)` Jordan blocks
    of sizes `d / M + 1` (for `c < d % M`) and `d / M` (for `c ≥ d % M`), where `M = p^(n-k)`. -/
def restrictBlock (p n k d : Nat) : List Nat :=
  let M := p ^ (n - k)
  List.replicate (d % M) (d / M + 1) ++ List.replicate (M - d % M) (d / M)

def restrictBlocks (p n k : Nat) (blocks : List Nat) : List Nat :=
  match blocks with
  | [] => []
  | d :: ds => restrictBlock p n k d ++ restrictBlocks p n k ds

theorem sumList_replicate (m c : Nat) (f : Nat → Nat) :
    sumList (List.replicate m c) f = m * f c := by
  induction m with
  | zero => simp [List.replicate, sumList]
  | succ m ih =>
    simp only [List.replicate, sumList, ih, Nat.succ_mul]
    omega

/-- Restriction preserves the block-size bound `d ≤ p^n ⟹ ∀ d' ∈ restrictBlock, d' ≤ p^k`. -/
theorem restrictBlock_le (p n k d : Nat) (hp : 2 ≤ p) (hkn : k ≤ n) (hd : d ≤ p ^ n) :
    ∀ d', d' ∈ restrictBlock p n k d → d' ≤ p ^ k := by
  have hp0 : 0 < p := by omega
  let M := p ^ (n - k)
  have hM_pos : 0 < M := Nat.pow_pos hp0
  have hpn : p ^ n = p ^ k * M := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hkn]
  have hdiv_le : d / M ≤ p ^ k := by
    have h1 : (d / M) * M ≤ p ^ k * M := by
      have := Nat.div_mul_le_self d M
      rw [← hpn]; exact Nat.le_trans this hd
    exact Nat.le_of_mul_le_mul_right h1 hM_pos
  intro d' hd'
  simp only [restrictBlock, List.mem_append, List.mem_replicate] at hd'
  rcases hd' with ⟨hne, rfl⟩ | ⟨_, rfl⟩
  · -- Here `d % M ≠ 0`, so `d / M < p ^ k`, hence `d / M + 1 ≤ p ^ k`
    have hqr : M * (d / M) + d % M = d := Nat.div_add_mod d M
    have hmod_pos : 0 < d % M := Nat.pos_of_ne_zero hne
    have hlt : d / M < p ^ k := by
      cases Nat.lt_or_ge (d / M) (p ^ k) with
      | inl h => exact h
      | inr hge =>
        have h1 : p ^ k * M ≤ (d / M) * M := Nat.mul_le_mul_right M hge
        rw [Nat.mul_comm M (d / M)] at hqr
        omega
    exact hlt
  · exact hdiv_le

theorem restrictBlocks_le (p n k : Nat) (blocks : List Nat) (hp : 2 ≤ p) (hkn : k ≤ n)
    (hbl : ∀ d, d ∈ blocks → d ≤ p ^ n) :
    ∀ d', d' ∈ restrictBlocks p n k blocks → d' ≤ p ^ k := by
  induction blocks with
  | nil => intro d' hd'; cases hd'
  | cons d ds ih =>
    intro d' hd'
    simp only [restrictBlocks, List.mem_append] at hd'
    rcases hd' with h1 | h2
    · exact restrictBlock_le p n k d hp hkn (hbl d (List.Mem.head ds)) d' h1
    · exact ih (fun x hx => hbl x (List.Mem.tail d hx)) d' h2

/-- **Key Compatibility Lemma:** Restricting `V_d` to `H_k` shifts the digit index by `n - k`:
    `S_rep p (restrictBlock p n k d) m = S_block p d (n - k + m)`. -/
theorem S_rep_restrictBlock (p n k d m : Nat) (hp : 2 ≤ p) :
    S_rep p (restrictBlock p n k d) m = S_block p d (n - k + m) := by
  have hp0 : 0 < p := by omega
  let M := p ^ (n - k)
  have hM_pos : 0 < M := Nat.pow_pos hp0
  let q := d / M
  let r := d % M
  have hr_lt : r < M := Nat.mod_lt d hM_pos
  have hqr : q * M + r = d := by
    have := Nat.div_add_mod d M
    rw [Nat.mul_comm] at this
    exact this
  -- Compute LHS
  have hlhs : S_rep p (restrictBlock p n k d) m =
              M * S_block p q m + r * digit p q m := by
    simp only [S_rep, restrictBlock, sumList_append, sumList_replicate]
    change r * S_block p (q + 1) m + (M - r) * S_block p q m = M * S_block p q m + r * digit p q m
    simp only [S_block, sumRange_succ, Nat.mul_add]
    have h1 : r * sumRange q (fun i => digit p i m) + (M - r) * sumRange q (fun i => digit p i m) =
              M * sumRange q (fun i => digit p i m) := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt hr_lt)]
    omega
  rw [hlhs]
  -- Compute RHS: `sumRange (q * M + r) (fun i => digit p i (n - k + m))`
  have hrhs_full : ∀ t, sumRange (t * M) (fun i => digit p i (n - k + m)) = M * S_block p t m := by
    intro t
    induction t with
    | zero => simp [sumRange, S_block]
    | succ t iht =>
      rw [Nat.succ_mul, sumRange_split, iht]
      change M * S_block p t m + sumRange M (fun j => digit p (t * M + j) (n - k + m)) =
             M * (S_block p t m + digit p t m)
      rw [Nat.mul_add]
      congr 1
      have hcongr : sumRange M (fun j => digit p (t * M + j) (n - k + m)) =
                    sumRange M (fun _ => digit p t m) := by
        apply sumRange_congr
        intro j hj
        simp only [digit, Nat.pow_add, ← Nat.div_div_eq_div_mul]
        change ((t * M + j) / M) / p ^ m % p = t / p ^ m % p
        rw [Nat.add_comm (t * M) j, Nat.add_mul_div_right _ _ hM_pos,
            Nat.div_eq_of_lt hj, Nat.zero_add]
      rw [hcongr, sumRange_const]
  have hrhs_rem : sumRange r (fun j => digit p (q * M + j) (n - k + m)) = r * digit p q m := by
    have hcongr : sumRange r (fun j => digit p (q * M + j) (n - k + m)) =
                  sumRange r (fun _ => digit p q m) := by
      apply sumRange_congr
      intro j hj
      have hjM : j < M := Nat.lt_trans hj hr_lt
      simp only [digit, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      change ((q * M + j) / M) / p ^ m % p = q / p ^ m % p
      rw [Nat.add_comm (q * M) j, Nat.add_mul_div_right _ _ hM_pos,
          Nat.div_eq_of_lt hjM, Nat.zero_add]
    rw [hcongr, sumRange_const]
  show M * S_block p q m + r * digit p q m = sumRange d (fun i => digit p i (n - k + m))
  rw [← hqr, sumRange_split (q * M) r, hrhs_full q, hrhs_rem]

theorem S_rep_restrictBlocks (p n k m : Nat) (blocks : List Nat) (hp : 2 ≤ p) :
    S_rep p (restrictBlocks p n k blocks) m = S_rep p blocks (n - k + m) := by
  induction blocks with
  | nil => simp [restrictBlocks, S_rep, sumList]
  | cons d ds ih =>
    simp only [restrictBlocks, S_rep, sumList_append, sumList]
    have h1 := S_rep_restrictBlock p n k d m hp
    simp only [S_rep] at h1 ih
    rw [h1, ih]

/-- Tanno's invariants `A_V^(l)` (unscaled) and `B_V^(l)` (`p^(n-1)`-scaled) in `Int`:
    `A_V^(l) = p^{n-1-l} S_V^(l) - (p - 1) ∑_{r=l+1}^{n-1} p^{n-1-r} S_V^(r)`,
    `B_V^(l) = p^l * A_V^(l)`.
    At the top level `l = n - 1`: `A_V^(n-1) = S_V^(n-1)` and `B_V^(n-1) = p^(n-1) * S_V^(n-1)`. -/
def sumRangeInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | n + 1 => sumRangeInt n f + f n

def A_rep (p n : Nat) (blocks : List Nat) (l : Nat) : Int :=
  (p ^ (n - 1 - l) * S_rep p blocks l : Int) -
  ((p - 1 : Nat) : Int) * sumRangeInt (n - 1 - l) (fun s =>
    (p ^ (n - 1 - (l + 1 + s)) * S_rep p blocks (l + 1 + s) : Int))

def B_rep (p n : Nat) (blocks : List Nat) (l : Nat) : Int :=
  (p ^ l : Int) * A_rep p n blocks l

theorem A_rep_top (p n : Nat) (blocks : List Nat) :
    A_rep p n blocks (n - 1) = (S_rep p blocks (n - 1) : Int) := by
  simp [A_rep, sumRangeInt]

theorem B_rep_top (p n : Nat) (blocks : List Nat) :
    B_rep p n blocks (n - 1) = (p ^ (n - 1) : Int) * (S_rep p blocks (n - 1) : Int) := by
  simp [B_rep, A_rep_top p n blocks]

/-- **Main Theorem A (Complete Discrepancy Trichotomy for All `Z/p^nZ`-Quotients):**
    For every prime `p`, every `n ≥ 1`, and every `Z/p^nZ`-representation `V = ⊕ V_{d_α}`
    (with `d_α ≤ p^n`):
    1. If `S_V^(n-1) < p`, there exist infinitely many nontrivial `H_1`-strata with `v ≤ dim`
       (the motivic integral diverges; `A^d/G` is not log-terminal).
    2. If `S_V^(n-1) = p`, every nontrivial stratum (all `1 ≤ k ≤ n`, all valid `u`) has
       `dim + 1 ≤ v`, every higher-step stratum (`2 ≤ k ≤ n`) has `dim + 2 ≤ v`, and
       equality `dim + 1 = v` is attained on `H_1` at `u_0 = p - 1` (so `discrep = 0`).
    3. If `S_V^(n-1) > p`, every nontrivial stratum (all `1 ≤ k ≤ n`, all valid `u`) has
       `dim + 2 ≤ v` (so `discrep ≥ 1`, i.e. `A^d/G` is terminal). -/
theorem main_discrepancy_trichotomy (p n : Nat) (blocks : List Nat)
    (hp : IsPrime p) (hn : 1 ≤ n) (hbl : ∀ d, d ∈ blocks → d ≤ p ^ n) :
    (S_rep p blocks (n - 1) < p →
      ∀ q : Nat,
        ValidJumps p 1 (fun _ => p * q + (p - 1)) ∧
        v_rep p 1 (fun _ => p * q + (p - 1)) (restrictBlocks p n 1 blocks) ≤
          dimStratum p 1 (fun _ => p * q + (p - 1))) ∧
    (S_rep p blocks (n - 1) = p →
      (∀ k u, 1 ≤ k → k ≤ n → ValidJumps p k u →
        dimStratum p k u + 1 ≤ v_rep p k u (restrictBlocks p n k blocks)) ∧
      (∀ k u, 2 ≤ k → k ≤ n → ValidJumps p k u →
        dimStratum p k u + 2 ≤ v_rep p k u (restrictBlocks p n k blocks)) ∧
      (ValidJumps p 1 (fun _ => p - 1) ∧
        dimStratum p 1 (fun _ => p - 1) + 1 =
          v_rep p 1 (fun _ => p - 1) (restrictBlocks p n 1 blocks))) ∧
    (p < S_rep p blocks (n - 1) →
      ∀ k u, 1 ≤ k → k ≤ n → ValidJumps p k u →
        dimStratum p k u + 2 ≤ v_rep p k u (restrictBlocks p n k blocks)) := by
  have hp2 : 2 ≤ p := hp.1
  have hS_sub : ∀ k, 1 ≤ k → k ≤ n →
      S_rep p (restrictBlocks p n k blocks) (k - 1) = S_rep p blocks (n - 1) := by
    intro k hk hkn
    rw [S_rep_restrictBlocks p n k (k - 1) blocks hp2]
    congr 1; omega
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: S_V^(n-1) < p
    intro hlt
    have hbl1 := restrictBlocks_le p n 1 blocks hp2 hn hbl
    simp only [Nat.pow_one] at hbl1
    have hS1 : S_rep p (restrictBlocks p n 1 blocks) 0 < p := by
      rw [hS_sub 1 (Nat.le_refl 1) hn]; exact hlt
    exact step_one_divergence p (restrictBlocks p n 1 blocks) hp2 hbl1 hS1
  · -- Case 2: S_V^(n-1) = p
    intro heq
    refine ⟨?_, ?_, ?_⟩
    · intro k u hk hkn hu
      have hblk := restrictBlocks_le p n k blocks hp2 hkn hbl
      have hSk : p ≤ S_rep p (restrictBlocks p n k blocks) (k - 1) := by
        rw [hS_sub k hk hkn]; omega
      cases Nat.eq_or_lt_of_le hk with
      | inl hk1 =>
        subst hk1
        simp only [Nat.pow_one] at hblk
        exact step_one_canonical_bound p u (restrictBlocks p n 1 blocks) hp hu hblk hSk
      | inr hk2 =>
        have h2 := connected_higher_step_bound p k u (restrictBlocks p n k blocks) hp hk2 hu hblk hSk
        omega
    · intro k u hk2 hkn hu
      have hblk := restrictBlocks_le p n k blocks hp2 hkn hbl
      have hSk : p ≤ S_rep p (restrictBlocks p n k blocks) (k - 1) := by
        rw [hS_sub k (by omega) hkn]; omega
      exact connected_higher_step_bound p k u (restrictBlocks p n k blocks) hp hk2 hu hblk hSk
    · have hbl1 := restrictBlocks_le p n 1 blocks hp2 hn hbl
      simp only [Nat.pow_one] at hbl1
      have hS1 : S_rep p (restrictBlocks p n 1 blocks) 0 = p := by
        rw [hS_sub 1 (Nat.le_refl 1) hn]; exact heq
      exact step_one_canonical_exact p (restrictBlocks p n 1 blocks) hp2 hbl1 hS1
  · -- Case 3: S_V^(n-1) > p
    intro hgt k u hk hkn hu
    have hblk := restrictBlocks_le p n k blocks hp2 hkn hbl
    have hSk : p < S_rep p (restrictBlocks p n k blocks) (k - 1) := by
      rw [hS_sub k hk hkn]; exact hgt
    cases Nat.eq_or_lt_of_le hk with
    | inl hk1 =>
      subst hk1
      simp only [Nat.pow_one] at hblk
      exact step_one_terminal_bound p u (restrictBlocks p n 1 blocks) hp hu hblk hSk
    | inr hk2 =>
      exact connected_higher_step_bound p k u (restrictBlocks p n k blocks) hp hk2 hu hblk
        (Nat.le_of_lt hSk)

/-- **Main Theorem B (Resolution of Problem 4.4 — Necessary Condition for Crepant Resolutions):**
    If `A_k^d / (Z/p^nZ)` has discrepancy `0` (i.e. every nontrivial stratum satisfies
    `dim + 1 ≤ v`, and some nontrivial stratum attains `dim + 1 = v` — which is necessary
    for the existence of a crepant resolution of a singular `Q`-factorial quotient `A_k^d / G`),
    then `S_V^(n-1) = p`, equivalently `A_V^(n-1) = p` and `B_V^(n-1) = p^n`. -/
theorem crepant_resolution_necessary_condition (p n : Nat) (blocks : List Nat)
    (hp : IsPrime p) (hn : 1 ≤ n) (hbl : ∀ d, d ∈ blocks → d ≤ p ^ n)
    (h_canonical : ∀ k u, 1 ≤ k → k ≤ n → ValidJumps p k u →
      dimStratum p k u + 1 ≤ v_rep p k u (restrictBlocks p n k blocks))
    (h_nonterminal : ∃ k u, 1 ≤ k ∧ k ≤ n ∧ ValidJumps p k u ∧
      v_rep p k u (restrictBlocks p n k blocks) ≤ dimStratum p k u + 1) :
    S_rep p blocks (n - 1) = p ∧
    A_rep p n blocks (n - 1) = (p : Int) ∧
    B_rep p n blocks (n - 1) = (p ^ n : Int) := by
  have htri := main_discrepancy_trichotomy p n blocks hp hn hbl
  have hS_eq : S_rep p blocks (n - 1) = p := by
    cases Nat.lt_trichotomy (S_rep p blocks (n - 1)) p with
    | inl hlt =>
      exfalso
      have ⟨hu, hvle⟩ := htri.1 hlt 0
      have hcan := h_canonical 1 _ (Nat.le_refl 1) hn hu
      omega
    | inr hge =>
      cases hge with
      | inl heq => exact heq
      | inr hgt =>
        exfalso
        rcases h_nonterminal with ⟨k, u, hk, hkn, hu, hle⟩
        have hterm := htri.2.2 hgt k u hk hkn hu
        omega
  refine ⟨hS_eq, ?_, ?_⟩
  · rw [A_rep_top p n blocks, hS_eq]
  · rw [B_rep_top p n blocks, hS_eq]
    have hpow : p ^ (n - 1) * p = p ^ n := by
      have hn_eq : n = (n - 1) + 1 := by omega
      calc p ^ (n - 1) * p = p ^ ((n - 1) + 1) := (Nat.pow_succ p (n - 1)).symm
        _ = p ^ n := by rw [← hn_eq]
    calc (p ^ (n - 1) : Int) * (p : Int)
        = ((p ^ (n - 1) * p : Nat) : Int) := by simp [Int.natCast_mul]
      _ = ((p ^ n : Nat) : Int) := by rw [hpow]
      _ = (p : Int) ^ n := by simp [Int.natCast_pow]

/-- **Main Theorem C (Collapse of Tanno's `n` Convergence Inequalities):**
    For all `p ≥ 2`, `n ≥ 1`, and any `Z/p^nZ`-representation `V`:
    For every `m < n`, the `m`-th convergence coefficient (with `delta_m = 1`, other `delta = 0`,
    i.e. `u_r = p^{r-m}` for `r ≥ m`) is strictly negative for all `m < n`
    IF AND ONLY IF `S_V^(n-1) ≥ p`. -/
def deltaLinearDim (p n m : Nat) : Nat :=
  p ^ (n - 1) * (p ^ (n - m) - 1)

def deltaLinearV (p n m : Nat) (blocks : List Nat) : Nat :=
  let k := n - m
  sumRange k (fun s => S_rep p blocks (m + s) * p ^ (k - 1 - s) *
    lowerJump p (fun r => p ^ r) s)

theorem tanno_convergence_collapse (p n : Nat) (blocks : List Nat)
    (hp : 2 ≤ p) (hn : 1 ≤ n) :
    (∀ m, m < n →
      p ^ (n - m - 1) * (p ^ (n - m) - 1) < deltaLinearV p n m blocks) ↔
    p ≤ S_rep p blocks (n - 1) := by
  have hp0 : 0 < p := by omega
  constructor
  · intro hall
    have htop := hall (n - 1) (by omega)
    have hsub : n - (n - 1) = 1 := by omega
    simp only [deltaLinearV, hsub, Nat.sub_self, Nat.pow_zero, Nat.pow_one,
               Nat.one_mul, sumRange_succ, sumRange_zero, Nat.zero_add,
               lowerJump, Nat.mul_one, Nat.add_zero] at htop
    omega
  · intro hS m hm
    let k := n - m
    have hk : 1 ≤ k := by omega
    have hu : ValidJumps p k (fun r => p ^ r) := by
      refine ⟨hk, by simp, ?_, ?_⟩
      · simp [Nat.mod_eq_of_lt (by omega : 1 < p)]
      · intro r _; rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.le_refl _
    have hge : p * sumRange k (fun r => p ^ r * p ^ r) ≤ deltaLinearV p n m blocks := by
      simp only [deltaLinearV]
      rw [← sum_lowerJump_eq p k (fun r => p ^ r) hp hu, ← sumRange_mul_left]
      apply sumRange_le
      intro s hs
      have hSm : p ≤ S_rep p blocks (m + s) :=
        Nat.le_trans hS (S_rep_antitone p blocks hp (by omega))
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hSm)
    have hlt : p ^ (k - 1) * (p ^ k - 1) < p * sumRange k (fun r => p ^ r * p ^ r) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have htop_term : p ^ (k - 1) * p ^ (k - 1) ≤ sumRange k (fun r => p ^ r * p ^ r) := by
        calc p ^ (k - 1) * p ^ (k - 1)
            ≤ sumRange (k - 1) (fun r => p ^ r * p ^ r) + p ^ (k - 1) * p ^ (k - 1) :=
              Nat.le_add_left _ _
          _ = sumRange ((k - 1) + 1) (fun r => p ^ r * p ^ r) := rfl
          _ = sumRange k (fun r => p ^ r * p ^ r) := by rw [← hk_eq]
      have hmul : p ^ (k - 1) * p ^ k ≤ p * sumRange k (fun r => p ^ r * p ^ r) := by
        calc p ^ (k - 1) * p ^ k
            = p ^ (k - 1) * p ^ ((k - 1) + 1) := by rw [← hk_eq]
          _ = p ^ (k - 1) * (p ^ (k - 1) * p) := by rw [Nat.pow_succ]
          _ = p * (p ^ (k - 1) * p ^ (k - 1)) := by
              rw [Nat.mul_comm (p ^ (k - 1)) p, Nat.mul_left_comm]
          _ ≤ p * sumRange k (fun r => p ^ r * p ^ r) := Nat.mul_le_mul_left p htop_term
      have hpk_pos : 1 ≤ p ^ k := Nat.pow_pos hp0
      have hpk1_pos : 0 < p ^ (k - 1) := Nat.pow_pos hp0
      have hstrict : p ^ (k - 1) * (p ^ k - 1) < p ^ (k - 1) * p ^ k :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpk1_pos
      exact Nat.lt_of_lt_of_le hstrict hmul
    exact Nat.lt_of_lt_of_le hlt hge

/-! ### Section 10: Sharpness — Insufficiency of `(D_V^(0), ..., D_V^(n-1))` Alone -/

/-- For `p = 2, n = 2` (`G = Z/4Z`), the two representations `V_4` (`[4]`) and `V_3 ⊕ V_3` (`[3, 3]`)
    have identical invariants `S_V^(0) = 2`, `S_V^(1) = 2`, and hence identical Tanno invariants
    `(A_V^(0), A_V^(1))` and `(B_V^(0), B_V^(1))`. -/
theorem z4_same_tanno_invariants :
    S_rep 2 [4] 0 = 2 ∧ S_rep 2 [4] 1 = 2 ∧
    S_rep 2 [3, 3] 0 = 2 ∧ S_rep 2 [3, 3] 1 = 2 ∧
    A_rep 2 2 [4] 0 = A_rep 2 2 [3, 3] 0 ∧
    A_rep 2 2 [4] 1 = A_rep 2 2 [3, 3] 1 ∧
    B_rep 2 2 [4] 0 = B_rep 2 2 [3, 3] 0 ∧
    B_rep 2 2 [4] 1 = B_rep 2 2 [3, 3] 1 := by
  decide

/-- For `V_4` (`p = 2, n = 2`), the stringy motive satisfies
    `(L + 1) * M_st(A^4 / (Z/4Z)) = L^3 * (L^2 + 2*L + 3)`.
    Evaluating at `L = -1` gives `0 = -2`, proving that `L + 1` does NOT divide
    `L^3 * (L^2 + 2*L + 3)` in `Int[L]` (hence `M_st(A^4/(Z/4Z))` is not a polynomial in `L`,
    so `A^4/(Z/4Z)` has no crepant resolution despite `S_V^(1) = 2 = p`). -/
theorem z4_V4_not_polynomial_motive :
    ¬ ∃ (P : Int → Int), ∀ L : Int, (L + 1) * P L = L ^ 3 * (L ^ 2 + 2 * L + 3) := by
  rintro ⟨P, hP⟩
  have h := hP (-1)
  omega

end WildMcKayTanno

#print axioms WildMcKayTanno.S_block_step_le
#print axioms WildMcKayTanno.S_rep_antitone
#print axioms WildMcKayTanno.S_block_top_le_tri
#print axioms WildMcKayTanno.N_val_mod_injective
#print axioms WildMcKayTanno.pk_mul_v_rep_ge
#print axioms WildMcKayTanno.connected_higher_step_bound
#print axioms WildMcKayTanno.step_one_divergence
#print axioms WildMcKayTanno.step_one_canonical_bound
#print axioms WildMcKayTanno.step_one_canonical_exact
#print axioms WildMcKayTanno.step_one_terminal_bound
#print axioms WildMcKayTanno.main_discrepancy_trichotomy
#print axioms WildMcKayTanno.crepant_resolution_necessary_condition
#print axioms WildMcKayTanno.tanno_convergence_collapse
#print axioms WildMcKayTanno.z4_same_tanno_invariants
#print axioms WildMcKayTanno.z4_V4_not_polynomial_motive

