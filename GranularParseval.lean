/-!
# The 2^d-Granular Parseval Theorem and Sparse Lagrange–Farkas Duality
## Pure-`Init` Lean 4.36.0 End-to-End Formalization (Zero Mathlib, Zero `sorryAx`)

Proves from first principles for arbitrary dimension `n` and degree `d`:
1. Exact binomial absorption (`choose_mul_choose`), integer granularity (`int_sq_ge_tangent`),
   and piecewise-linear integer Cauchy–Schwarz (`list_sum_sq_ge_psi`).
2. Exact Walsh–Fourier orthogonality (`chi_orthogonality`) and Parseval's identity on `{0, 1}^n`
   (`parseval_int`, `parseval_bool`).
3. Exact `2^d`-Granularity of Fourier coefficients of degree-≤ `d` integer multilinear
   Boolean functions (`fourier_monomial`, `granular_2d_fourier`, `granular_parseval_cube`).
4. Exact Level-Sum and Hamming-Layer symmetrization identities (`fourier_level_sum_eq`,
   `hamming_layer_count_eq`), `2^d`-Granular Parseval Tangent Theorem (`granular_parseval_tangent`),
   and Master Sparse `(d+1)`-Node Lagrange–Farkas Duality Theorem (`lagrange_farkas_contradiction`).
-/

namespace GranularParseval

/-! ### Section 1: Binomial Coefficients and Integer Granularity Inequalities -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_gt (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [choose]
      rw [ih k' (by omega), ih (k' + 1) (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, ih, choose_gt n (n + 1) (by omega)]

theorem choose_pos (n k : Nat) (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; decide
  | succ n ih =>
    cases k with
    | zero => simp [choose_zero_right]
    | succ k' =>
      simp only [choose]
      have h1 := ih k' (by omega)
      omega

theorem choose_one_right (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, choose_zero_right, ih]
    omega

/-- Binomial absorption identity: `C(n, k) * C(k, r) = C(n, r) * C(n - r, k - r)` for `r ≤ k ≤ n`. -/
theorem choose_mul_choose (n k r : Nat) (hrk : r ≤ k) (hkn : k ≤ n) :
    choose n k * choose k r = choose n r * choose (n - r) (k - r) := by
  induction n generalizing k r with
  | zero =>
    have hk : k = 0 := by omega
    have hr : r = 0 := by omega
    subst hk; subst hr; rfl
  | succ n ih =>
    cases k with
    | zero =>
      have hr : r = 0 := by omega
      subst hr; simp [choose_zero_right]
    | succ k' =>
      cases r with
      | zero =>
        simp [choose_zero_right]
      | succ r' =>
        have hrk' : r' ≤ k' := by omega
        have hkn' : k' ≤ n := by omega
        have hsub : n + 1 - (r' + 1) = n - r' := by omega
        have hsubk : k' + 1 - (r' + 1) = k' - r' := by omega
        rw [hsub, hsubk]
        simp only [choose]
        by_cases hkn1 : k' + 1 ≤ n
        · have h1 := ih k' r' hrk' hkn'
          have h2 := ih (k' + 1) (r' + 1) (by omega) hkn1
          by_cases hr1k : r' + 1 ≤ k'
          · have h3 := ih k' (r' + 1) hr1k hkn'
            have hstep1 : choose n (k' + 1) * (choose k' r' + choose k' (r' + 1)) =
                choose n (r' + 1) * choose (n - (r' + 1)) (k' - r') := by
              have : choose k' r' + choose k' (r' + 1) = choose (k' + 1) (r' + 1) := rfl
              rw [this, h2]
              have : k' + 1 - (r' + 1) = k' - r' := by omega
              rw [this]
            have hpascal : choose (n - r') (k' - r') =
                choose (n - (r' + 1)) (k' - (r' + 1)) + choose (n - (r' + 1)) (k' - r') := by
              have hn : n - r' = (n - (r' + 1)) + 1 := by omega
              have hk : k' - r' = (k' - (r' + 1)) + 1 := by omega
              rw [hn, hk]; rfl
            calc
              (choose n k' + choose n (k' + 1)) * (choose k' r' + choose k' (r' + 1))
                = choose n k' * choose k' r' + choose n k' * choose k' (r' + 1) +
                  choose n (k' + 1) * (choose k' r' + choose k' (r' + 1)) := by
                  rw [Nat.add_mul, Nat.mul_add]
              _ = choose n r' * choose (n - r') (k' - r') +
                  choose n (r' + 1) * choose (n - (r' + 1)) (k' - (r' + 1)) +
                  choose n (r' + 1) * choose (n - (r' + 1)) (k' - r') := by
                  rw [hstep1, h1, h3]
              _ = choose n r' * choose (n - r') (k' - r') +
                  choose n (r' + 1) * (choose (n - (r' + 1)) (k' - (r' + 1)) +
                    choose (n - (r' + 1)) (k' - r')) := by
                  rw [Nat.add_assoc, ← Nat.mul_add]
              _ = (choose n r' + choose n (r' + 1)) * choose (n - r') (k' - r') := by
                  rw [← hpascal, Nat.add_mul]
          · have hrk_eq : r' = k' := by omega
            have hz1 : choose k' (r' + 1) = 0 := choose_gt k' (r' + 1) (by omega)
            have hs1 : choose k' r' = 1 := by rw [hrk_eq]; exact choose_self k'
            have hz2 : k' - r' = 0 := by omega
            rw [hz1, hs1, hz2, choose_zero_right]
            simp [hrk_eq]
        · have hkn_eq : k' = n := by omega
          have hz1 : choose n (k' + 1) = 0 := choose_gt n (k' + 1) (by omega)
          have hs1 : choose n k' = 1 := by rw [hkn_eq]; exact choose_self n
          have hself : choose (n - r') (k' - r') = 1 := by rw [hkn_eq]; exact choose_self (n - r')
          rw [hz1, hs1, hself, hkn_eq]
          simp

/-- Exact piecewise-linear minimum of `∑ m_i^2` over `N` integers summing to `S`. -/
def psi (S N : Nat) : Nat :=
  if N = 0 then 0
  else
    let q := S / N
    let r := S % N
    (N - r) * (q * q) + r * ((q + 1) * (q + 1))

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

def listSumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + listSumSq xs

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have eq : a * a = (-a) * (-a) := (Int.neg_mul_neg a a).symm
    rw [eq]
    exact Int.mul_nonneg h' h'

theorem int_sq_ge_natAbs (m : Int) : (m.natAbs : Int) ≤ m * m := by
  have h : (m.natAbs : Int) * (m.natAbs : Int) = m * m := by
    cases m with
    | ofNat k => simp
    | negSucc k =>
      simp only [Int.natAbs]
      have : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
      rw [this, Int.neg_mul_neg]
  rw [← h]
  have hn : 0 ≤ (m.natAbs : Int) := Int.natCast_nonneg _
  by_cases hz : m.natAbs = 0
  · simp [hz]
  · have h1 : (1 : Int) ≤ (m.natAbs : Int) := by omega
    calc (m.natAbs : Int) = (m.natAbs : Int) * 1 := (Int.mul_one _).symm
      _ ≤ (m.natAbs : Int) * (m.natAbs : Int) := Int.mul_le_mul_of_nonneg_left h1 hn

/-- Integer granularity tangent bound: for all `m, q : Int`, `(2q+1)m - q(q+1) ≤ m^2`. -/
theorem int_sq_ge_tangent (m q : Int) : (2 * q + 1) * m - q * (q + 1) ≤ m * m := by
  have hprod : 0 ≤ (m - q) * (m - q - 1) := by
    by_cases h : q < m
    · exact Int.mul_nonneg (by omega) (by omega)
    · have heq : (m - q) * (m - q - 1) = (-(m - q)) * (-(m - q - 1)) := (Int.neg_mul_neg _ _).symm
      rw [heq]
      exact Int.mul_nonneg (by omega) (by omega)
  have hexpand : (m - q) * (m - q - 1) = m * m - ((2 * q + 1) * m - q * (q + 1)) := by
    grind
  omega

theorem list_sum_sq_ge_tangent_pos (L : List Int) (q : Int) :
    (2 * q + 1) * listSum L - (L.length : Int) * (q * (q + 1)) ≤ listSumSq L := by
  induction L with
  | nil => simp [listSum, listSumSq]
  | cons x xs ih =>
    simp only [listSum, listSumSq, List.length_cons]
    have hx := int_sq_ge_tangent x q
    grind

theorem list_sum_sq_ge_tangent_neg (L : List Int) (q : Int) :
    (2 * q + 1) * (-(listSum L)) - (L.length : Int) * (q * (q + 1)) ≤ listSumSq L := by
  induction L with
  | nil => simp [listSum, listSumSq]
  | cons x xs ih =>
    simp only [listSum, listSumSq, List.length_cons]
    have hx := int_sq_ge_tangent (-x) q
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [hsq] at hx
    grind

theorem list_sum_sq_ge_tangent_abs (L : List Int) (q : Int) :
    (2 * q + 1) * ((listSum L).natAbs : Int) - (L.length : Int) * (q * (q + 1)) ≤ listSumSq L := by
  by_cases h : 0 ≤ listSum L
  · have habs : ((listSum L).natAbs : Int) = listSum L := Int.natAbs_of_nonneg h
    rw [habs]
    exact list_sum_sq_ge_tangent_pos L q
  · have habs : ((listSum L).natAbs : Int) = -(listSum L) := by omega
    rw [habs]
    exact list_sum_sq_ge_tangent_neg L q

/-- Exact piecewise-linear integer Cauchy–Schwarz: `∑_{m ∈ L} m^2 ≥ psi(|∑ L|, |L|)`. -/
theorem list_sum_sq_ge_psi (L : List Int) :
    (psi (listSum L).natAbs L.length : Int) ≤ listSumSq L := by
  cases L with
  | nil => simp [psi, listSumSq]
  | cons x xs =>
    let L' := x :: xs
    have hNpos : L'.length ≠ 0 := by simp [L']
    let N := L'.length
    let S := (listSum L').natAbs
    let q := S / N
    let r := S % N
    have hdiv : N * q + r = S := Nat.div_add_mod S N
    have hrlt : r < N := Nat.mod_lt S (by omega)
    have hpsi_eq : (psi S N : Int) =
        (2 * (q : Int) + 1) * (S : Int) - (N : Int) * ((q : Int) * ((q : Int) + 1)) := by
      have hS_int : (S : Int) = (N : Int) * (q : Int) + (r : Int) := by omega
      have hpsi_def : psi S N = (N - r) * (q * q) + r * ((q + 1) * (q + 1)) := by
        simp [psi, hNpos, q, r, N]
      rw [hpsi_def]
      have hcast1 : (((N - r) * (q * q) + r * ((q + 1) * (q + 1)) : Nat) : Int) =
          ((N : Int) - (r : Int)) * ((q : Int) * (q : Int)) +
          (r : Int) * (((q : Int) + 1) * ((q : Int) + 1)) := by
        have hNr : ((N - r : Nat) : Int) = (N : Int) - (r : Int) := by omega
        simp only [Int.natCast_add, Int.natCast_mul, hNr]; rfl
      rw [hcast1, hS_int]
      grind
    rw [hpsi_eq]
    exact list_sum_sq_ge_tangent_abs L' (q : Int)

theorem list_sum_sq_ge_abs_sum (L : List Int) : ((listSum L).natAbs : Int) ≤ listSumSq L := by
  have h := list_sum_sq_ge_tangent_abs L 0
  simp at h
  exact h

/-- Quadratic tangent inequality for `F_0 = S_0 / 2^d` at rational `t_0 = p_0 / q_0`:
    `q_0^2 * S_0^2 ≥ 2 * p_0 * q_0 * 2^d * S_0 - p_0^2 * 4^d`. -/
theorem quad_tangent_int (S0 p0 q0 pow2d : Int) :
    2 * p0 * q0 * pow2d * S0 - p0 * p0 * (pow2d * pow2d) ≤ q0 * q0 * (S0 * S0) := by
  have hsq : 0 ≤ (q0 * S0 - p0 * pow2d) * (q0 * S0 - p0 * pow2d) := int_sq_nonneg _
  have hexp : (q0 * S0 - p0 * pow2d) * (q0 * S0 - p0 * pow2d) =
      q0 * q0 * (S0 * S0) - (2 * p0 * q0 * pow2d * S0 - p0 * p0 * (pow2d * pow2d)) := by
    grind
  omega

/-! ### Section 2: Exact Boolean-Cube Fourier Analysis on `{0, 1}^n` -/

def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).map (false :: ·) ++ (allBits n).map (true :: ·)

def popcount : List Bool → Nat
  | [] => 0
  | false :: xs => popcount xs
  | true :: xs => popcount xs + 1

def xorBits : List Bool → List Bool → List Bool
  | [], [] => []
  | a :: as, b :: bs => (xor a b) :: xorBits as bs
  | _, _ => []

def subsetBits : List Bool → List Bool → Bool
  | [], [] => true
  | a :: as, b :: bs => ((!a) || b) && subsetBits as bs
  | _, _ => false

def chi : List Bool → List Bool → Int
  | [], [] => 1
  | a :: as, b :: bs => (if a && b then (-1 : Int) else 1) * chi as bs
  | _, _ => 1

def monom : List Bool → List Bool → Int
  | T, x => if subsetBits T x then 1 else 0

def sumOver {α : Type} (L : List α) (f : α → Int) : Int :=
  match L with
  | [] => 0
  | x :: xs => f x + sumOver xs f

theorem sumOver_zero {α : Type} (L : List α) : sumOver L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [sumOver, ih]

theorem sumOver_append {α : Type} (L1 L2 : List α) (f : α → Int) :
    sumOver (L1 ++ L2) f = sumOver L1 f + sumOver L2 f := by
  induction L1 with
  | nil => simp [sumOver]
  | cons x xs ih => simp [sumOver, ih]; omega

theorem sumOver_map {α β : Type} (L : List α) (g : α → β) (f : β → Int) :
    sumOver (L.map g) f = sumOver L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [sumOver, ih]

theorem sumOver_add {α : Type} (L : List α) (f g : α → Int) :
    sumOver L (fun x => f x + g x) = sumOver L f + sumOver L g := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [sumOver, ih]; omega

theorem sumOver_mul_left {α : Type} (L : List α) (c : Int) (f : α → Int) :
    sumOver L (fun x => c * f x) = c * sumOver L f := by
  induction L with
  | nil => simp [sumOver]
  | cons x xs ih => simp [sumOver, ih, Int.mul_add]

theorem sumOver_mul_right {α : Type} (L : List α) (c : Int) (f : α → Int) :
    sumOver L (fun x => f x * c) = sumOver L f * c := by
  induction L with
  | nil => simp [sumOver]
  | cons x xs ih => simp [sumOver, ih, Int.add_mul]

theorem sumOver_congr {α : Type} (L : List α) (f g : α → Int) (h : ∀ x ∈ L, f x = g x) :
    sumOver L f = sumOver L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOver]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumOver_le_sumOver {α : Type} (L : List α) (f g : α → Int) (h : ∀ x ∈ L, f x ≤ g x) :
    sumOver L f ≤ sumOver L g := by
  induction L with
  | nil => simp [sumOver]
  | cons x xs ih =>
    simp only [sumOver]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sumOver_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Int) :
    sumOver A (fun a => sumOver B (fun b => f a b)) =
    sumOver B (fun b => sumOver A (fun a => f a b)) := by
  induction A with
  | nil =>
    simp only [sumOver]
    exact (sumOver_zero B).symm
  | cons a as iha =>
    simp only [sumOver, iha, ← sumOver_add]

theorem mem_allBits_length (n : Nat) (x : List Bool) (hx : x ∈ allBits n) : x.length = n := by
  induction n generalizing x with
  | zero =>
    simp [allBits] at hx
    subst hx; rfl
  | succ n ih =>
    simp only [allBits, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · simp [ih y hy]
    · simp [ih y hy]

theorem allBits_length (n : Nat) : (allBits n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [allBits, ih, Nat.pow_succ]
    omega

theorem chi_mul_xor (S T x : List Bool) (hST : S.length = T.length) (hTx : T.length = x.length) :
    chi S x * chi T x = chi (xorBits S T) x := by
  induction S generalizing T x with
  | nil =>
    cases T <;> cases x <;> simp at hST hTx ⊢ <;> rfl
  | cons a as ih =>
    cases T with
    | nil => simp at hST
    | cons b bs =>
      cases x with
      | nil => simp at hTx
      | cons c cs =>
        simp only [List.length_cons] at hST hTx
        simp only [chi, xorBits]
        have hrec := ih bs cs (by omega) (by omega)
        have hstep : (if a && c then (-1 : Int) else 1) * (if b && c then (-1 : Int) else 1) =
            (if xor a b && c then (-1 : Int) else 1) := by
          cases a <;> cases b <;> cases c <;> decide
        grind

theorem popcount_xor_zero_iff (S T : List Bool) (hST : S.length = T.length) :
    popcount (xorBits S T) = 0 ↔ S = T := by
  induction S generalizing T with
  | nil =>
    cases T with
    | nil => simp [xorBits, popcount]
    | cons _ _ => simp at hST
  | cons a as ih =>
    cases T with
    | nil => simp at hST
    | cons b bs =>
      simp only [List.length_cons] at hST
      have hrec := ih bs (by omega)
      cases a <;> cases b <;> simp [xorBits, popcount, hrec]

/-- Exact character sum over `{0, 1}^n`: `∑_x χ_S(x) = 2^n` if `S = 0^n`, else `0`. -/
theorem sum_chi_allBits (n : Nat) (S : List Bool) (hS : S.length = n) :
    sumOver (allBits n) (fun x => chi S x) = if popcount S = 0 then ((2 ^ n : Nat) : Int) else 0 := by
  induction n generalizing S with
  | zero =>
    cases S with
    | nil => simp [allBits, sumOver, chi, popcount]
    | cons _ _ => simp at hS
  | succ n ih =>
    cases S with
    | nil => simp at hS
    | cons a as =>
      simp only [List.length_cons] at hS
      simp only [allBits, sumOver_append, sumOver_map]
      have h1 : sumOver (allBits n) (fun x => chi (a :: as) (false :: x)) =
          sumOver (allBits n) (fun x => chi as x) := by
        apply sumOver_congr; intro x _
        cases a <;> simp [chi]
      have h2 : sumOver (allBits n) (fun x => chi (a :: as) (true :: x)) =
          (if a then (-1 : Int) else 1) * sumOver (allBits n) (fun x => chi as x) := by
        rw [← sumOver_mul_left]
        apply sumOver_congr; intro x _
        cases a <;> simp [chi]
      rw [h1, h2, ih as (by omega)]
      cases a with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, popcount]
        by_cases hp : popcount as = 0
        · simp only [hp, ↓reduceIte]
          rw [Nat.pow_succ]; omega
        · simp [hp]
      | true =>
        simp only [↓reduceIte, popcount]
        have hne : popcount as + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        split <;> omega

/-- Exact Walsh–Fourier orthogonality on `{0, 1}^n`. -/
theorem chi_orthogonality (n : Nat) (S T : List Bool) (hS : S.length = n) (hT : T.length = n) :
    sumOver (allBits n) (fun x => chi S x * chi T x) = if S = T then ((2 ^ n : Nat) : Int) else 0 := by
  have h1 : sumOver (allBits n) (fun x => chi S x * chi T x) =
      sumOver (allBits n) (fun x => chi (xorBits S T) x) := by
    apply sumOver_congr; intro x hx
    exact chi_mul_xor S T x (by omega) (by rw [hT, mem_allBits_length n x hx])
  rw [h1]
  have hlen : (xorBits S T).length = n := by
    clear h1
    induction n generalizing S T with
    | zero => cases S <;> cases T <;> simp at hS hT ⊢ <;> rfl
    | succ n ih =>
      cases S with
      | nil => simp at hS
      | cons a as =>
        cases T with
        | nil => simp at hT
        | cons b bs =>
          simp only [List.length_cons] at hS hT
          simp [xorBits, ih as bs (by omega) (by omega)]
  rw [sum_chi_allBits n (xorBits S T) hlen]
  have hiff := popcount_xor_zero_iff S T (by omega)
  by_cases hEq : S = T
  · have hz : popcount (xorBits S T) = 0 := hiff.mpr hEq
    simp only [hz, ↓reduceIte]
    simp only [hEq, ↓reduceIte]
  · have hnz : popcount (xorBits S T) ≠ 0 := fun h => hEq (hiff.mp h)
    simp only [hnz, ↓reduceIte]
    simp only [hEq, ↓reduceIte]

/-- Unnormalized Walsh–Hadamard coefficient `H g n S = 2^n * g^(S) = ∑_{x ∈ {0,1}^n} g(x) χ_S(x)`. -/
def walshH (g : List Bool → Int) (n : Nat) (S : List Bool) : Int :=
  sumOver (allBits n) (fun x => g x * chi S x)

theorem sumOver_ite_eq {α : Type} [DecidableEq α] (L : List α) (x : α) (f : α → Int)
    (hnodup : L.Nodup) (hmem : x ∈ L) :
    sumOver L (fun y => if x = y then f y else 0) = f x := by
  induction L with
  | nil => cases hmem
  | cons a as ih =>
    simp only [List.nodup_cons] at hnodup
    simp only [sumOver]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      have hzero : sumOver as (fun y => if x = y then f y else 0) = 0 := by
        rw [sumOver_congr as _ (fun _ => 0) (fun y hy => by
          have hne : x ≠ y := fun h => hnodup.1 (h ▸ hy)
          simp [hne])]
        exact sumOver_zero as
      omega
    · simp only [hxa, ↓reduceIte, Int.zero_add]
      have hmem' : x ∈ as := by
        cases hmem with
        | head => exact absurd rfl hxa
        | tail _ hm => exact hm
      exact ih hnodup.2 hmem'

theorem nodup_map_cons {α : Type} (b : α) (L : List (List α)) (h : L.Nodup) :
    (L.map (b :: ·)).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih h.2⟩
    intro ⟨y, hy, heq⟩
    have hxy : y = x := (List.cons.inj heq).2
    exact h.1 (hxy ▸ hy)

theorem allBits_nodup (n : Nat) : (allBits n).Nodup := by
  induction n with
  | zero => simp [allBits]
  | succ n ih =>
    simp only [allBits, List.nodup_append]
    refine ⟨nodup_map_cons false _ ih, nodup_map_cons true _ ih, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    simp at hab

theorem chi_symm (S x : List Bool) : chi S x = chi x S := by
  induction S generalizing x with
  | nil => cases x <;> rfl
  | cons a as ih =>
    cases x with
    | nil => rfl
    | cons b bs =>
      simp only [chi, Bool.and_comm a b, ih bs]

/-- Exact Parseval's identity for ANY `g : {0, 1}^n → Int`:
    `∑_S (2^n g^(S))^2 = 2^n ∑_x g(x)^2`. -/
theorem parseval_int (n : Nat) (g : List Bool → Int) :
    sumOver (allBits n) (fun S => walshH g n S * walshH g n S) =
    ((2 ^ n : Nat) : Int) * sumOver (allBits n) (fun x => g x * g x) := by
  have h1 : sumOver (allBits n) (fun S => walshH g n S * walshH g n S) =
      sumOver (allBits n) (fun S =>
        sumOver (allBits n) (fun x => sumOver (allBits n) (fun y => (g x * g y) * (chi x S * chi y S)))) := by
    apply sumOver_congr; intro S _
    simp only [walshH]
    rw [← sumOver_mul_right]
    apply sumOver_congr; intro x _
    rw [← sumOver_mul_left]
    apply sumOver_congr; intro y _
    rw [chi_symm S x, chi_symm S y]
    grind
  rw [h1]
  rw [sumOver_swap (allBits n) (allBits n)]
  have h2 : sumOver (allBits n) (fun x =>
      sumOver (allBits n) (fun S => sumOver (allBits n) (fun y => (g x * g y) * (chi x S * chi y S)))) =
      sumOver (allBits n) (fun x => ((2 ^ n : Nat) : Int) * (g x * g x)) := by
    apply sumOver_congr; intro x hx
    rw [sumOver_swap (allBits n) (allBits n)]
    have h3 : sumOver (allBits n) (fun y => sumOver (allBits n) (fun S => (g x * g y) * (chi x S * chi y S))) =
        sumOver (allBits n) (fun y => if x = y then (g x * g y) * ((2 ^ n : Nat) : Int) else 0) := by
      apply sumOver_congr; intro y hy
      rw [sumOver_mul_left, chi_orthogonality n x y (mem_allBits_length n x hx) (mem_allBits_length n y hy)]
      split <;> simp
    rw [h3, sumOver_ite_eq (allBits n) x (fun y => (g x * g y) * ((2 ^ n : Nat) : Int)) (allBits_nodup n) hx]
    exact Int.mul_comm _ _
  rw [h2, sumOver_mul_left]

/-- Exact Parseval's identity for Boolean `g` (`g x = 0 ∨ g x = 1`):
    `∑_S (H_g(S))^2 = 2^n * H_g(0^n)`. -/
theorem parseval_bool (n : Nat) (g : List Bool → Int)
    (hbool : ∀ x ∈ allBits n, g x = 0 ∨ g x = 1) :
    sumOver (allBits n) (fun S => walshH g n S * walshH g n S) =
    ((2 ^ n : Nat) : Int) * walshH g n (List.replicate n false) := by
  rw [parseval_int]
  congr 1
  simp only [walshH]
  apply sumOver_congr; intro x hx
  have hchi : chi (List.replicate n false) x = 1 := by
    have hlen := mem_allBits_length n x hx
    clear hx hbool
    induction n generalizing x with
    | zero => cases x with | nil => rfl | cons _ _ => simp at hlen
    | succ n ih =>
      cases x with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.length_cons] at hlen
        simp [List.replicate, chi, ih bs (by omega)]
  rw [hchi, Int.mul_one]
  rcases hbool x hx with h0 | h1
  · simp [h0]
  · simp [h1]

def signPow (k : Nat) : Int := if k % 2 = 0 then 1 else -1

theorem signPow_succ (k : Nat) : signPow (k + 1) = -signPow k := by
  simp only [signPow]
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

theorem popcount_le_length (v : List Bool) : popcount v ≤ v.length := by
  induction v with
  | nil => simp [popcount]
  | cons a as ih => cases a <;> simp [popcount] <;> omega

/-- Exact Walsh–Fourier transform of a single monomial `m_T(x) = ∏_{i ∈ T} x_i`:
    `∑_x m_T(x) χ_S(x) = (-1)^{|S|} * 2^{n - |T|}` if `S ⊆ T`, else `0`. -/
theorem fourier_monomial (n : Nat) (T S : List Bool) (hT : T.length = n) (hS : S.length = n) :
    walshH (monom T) n S =
    if subsetBits S T then signPow (popcount S) * ((2 ^ (n - popcount T) : Nat) : Int) else 0 := by
  induction n generalizing T S with
  | zero =>
    cases T with
    | cons _ _ => simp at hT
    | nil =>
      cases S with
      | cons _ _ => simp at hS
      | nil => simp [walshH, allBits, sumOver, monom, subsetBits, chi, popcount, signPow]
  | succ n ih =>
    cases T with
    | nil => simp at hT
    | cons t ts =>
      cases S with
      | nil => simp at hS
      | cons s ss =>
        simp only [List.length_cons] at hT hS
        simp only [walshH, allBits, sumOver_append, sumOver_map]
        have ih' := ih ts ss (by omega) (by omega)
        have hpop : popcount ts ≤ n := by
          have := popcount_le_length ts; omega
        cases t with
        | false =>
          have h0 : sumOver (allBits n) (fun x => monom (false :: ts) (false :: x) * chi (s :: ss) (false :: x)) =
              walshH (monom ts) n ss := by
            simp only [walshH]; apply sumOver_congr; intro x _
            cases s <;> simp [monom, subsetBits, chi]
          have h1 : sumOver (allBits n) (fun x => monom (false :: ts) (true :: x) * chi (s :: ss) (true :: x)) =
              (if s then (-1 : Int) else 1) * walshH (monom ts) n ss := by
            simp only [walshH, ← sumOver_mul_left]; apply sumOver_congr; intro x _
            cases s <;> simp [monom, subsetBits, chi]
            grind
          rw [h0, h1, ih']
          cases s with
          | false =>
            simp only [subsetBits, popcount, Bool.not_false, Bool.true_or, Bool.true_and,
                       Bool.false_eq_true, ↓reduceIte, Int.one_mul]
            by_cases hsub : subsetBits ss ts = true
            · simp only [hsub, ↓reduceIte]
              have hpow : ((2 ^ (n + 1 - popcount ts) : Nat) : Int) =
                  ((2 ^ (n - popcount ts) : Nat) : Int) + ((2 ^ (n - popcount ts) : Nat) : Int) := by
                have hsubn : n + 1 - popcount ts = (n - popcount ts) + 1 := by omega
                rw [hsubn, Nat.pow_succ]; omega
              rw [hpow, Int.mul_add]
            · simp [hsub]
          | true =>
            simp only [subsetBits, Bool.not_true, Bool.false_or, Bool.false_and,
                       Bool.false_eq_true, ↓reduceIte]
            split <;> omega
        | true =>
          have h0 : sumOver (allBits n) (fun x => monom (true :: ts) (false :: x) * chi (s :: ss) (false :: x)) = 0 := by
            rw [sumOver_congr (allBits n) _ (fun _ => 0) (fun x _ => by simp [monom, subsetBits])]
            exact sumOver_zero _
          have h1 : sumOver (allBits n) (fun x => monom (true :: ts) (true :: x) * chi (s :: ss) (true :: x)) =
              (if s then (-1 : Int) else 1) * walshH (monom ts) n ss := by
            simp only [walshH, ← sumOver_mul_left]; apply sumOver_congr; intro x _
            cases s <;> simp [monom, subsetBits, chi]
            grind
          rw [h0, h1, ih', Int.zero_add]
          have hsub : n + 1 - (popcount ts + 1) = n - popcount ts := by omega
          cases s with
          | false =>
            simp only [subsetBits, popcount, Bool.not_false, Bool.true_or, Bool.true_and,
                       Bool.false_eq_true, ↓reduceIte, Int.one_mul, hsub]
          | true =>
            simp only [subsetBits, popcount, Bool.not_true, Bool.false_or, Bool.true_and,
                       ↓reduceIte, hsub, signPow_succ]
            split
            · grind
            · simp

theorem subsetBits_popcount_le (S T : List Bool) (hST : S.length = T.length)
    (hsub : subsetBits S T = true) : popcount S ≤ popcount T := by
  induction S generalizing T with
  | nil => simp [popcount]
  | cons a as ih =>
    cases T with
    | nil => simp at hST
    | cons b bs =>
      simp only [List.length_cons] at hST
      simp only [subsetBits, Bool.and_eq_true] at hsub
      have hrec := ih bs (by omega) hsub.2
      cases a <;> cases b <;> simp [popcount] at hsub ⊢ <;> omega

/-- A degree-≤ `d` integer multilinear polynomial on `{0, 1}^n` evaluated at `x`. -/
def evalPoly (n d : Nat) (c : List Bool → Int) (x : List Bool) : Int :=
  sumOver (allBits n) (fun T => if popcount T ≤ d then c T * monom T x else 0)

/-- The exact integer `2^d`-scaled Fourier coefficient `m_S = 2^d * g^(S) ∈ Int`. -/
def granularCoeff (n d : Nat) (c : List Bool → Int) (S : List Bool) : Int :=
  signPow (popcount S) *
    sumOver (allBits n) (fun T =>
      if popcount T ≤ d ∧ subsetBits S T = true then c T * ((2 ^ (d - popcount T) : Nat) : Int) else 0)

/-- **Theorem (`granular_2d_fourier` — The `2^d`-Granularity Theorem):**
    For any degree-≤ `d` integer multilinear polynomial `g` on `{0, 1}^n` (`d ≤ n`)
    and every subset `S ⊆ [n]`:
    `(2^d) * H_g(S) = (2^n) * m_S`, where `m_S = granularCoeff n d c S ∈ Int`. -/
theorem granular_2d_fourier (n d : Nat) (hdn : d ≤ n) (c : List Bool → Int)
    (S : List Bool) (hS : S.length = n) :
    ((2 ^ d : Nat) : Int) * walshH (evalPoly n d c) n S =
    ((2 ^ n : Nat) : Int) * granularCoeff n d c S := by
  simp only [walshH, evalPoly, granularCoeff]
  have h1 : sumOver (allBits n) (fun x =>
      sumOver (allBits n) (fun T => if popcount T ≤ d then c T * monom T x else 0) * chi S x) =
      sumOver (allBits n) (fun T =>
        if popcount T ≤ d then c T * walshH (monom T) n S else 0) := by
    have hinner : sumOver (allBits n) (fun x =>
        sumOver (allBits n) (fun T => if popcount T ≤ d then c T * monom T x else 0) * chi S x) =
        sumOver (allBits n) (fun x =>
          sumOver (allBits n) (fun T => if popcount T ≤ d then c T * (monom T x * chi S x) else 0)) := by
      apply sumOver_congr; intro x _
      rw [← sumOver_mul_right]
      apply sumOver_congr; intro T _
      split
      · exact Int.mul_assoc _ _ _
      · simp
    rw [hinner, sumOver_swap]
    apply sumOver_congr; intro T _
    split
    · rw [sumOver_mul_left]; rfl
    · exact sumOver_zero _
  rw [h1, ← sumOver_mul_left]
  rw [← Int.mul_assoc, Int.mul_comm ((2 ^ n : Nat) : Int) (signPow (popcount S)), Int.mul_assoc,
      ← sumOver_mul_left, ← sumOver_mul_left]
  apply sumOver_congr; intro T hTmem
  have hTlen := mem_allBits_length n T hTmem
  by_cases hTd : popcount T ≤ d
  · simp only [hTd, ↓reduceIte, true_and]
    rw [fourier_monomial n T S hTlen hS]
    by_cases hsub : subsetBits S T = true
    · simp only [hsub, ↓reduceIte]
      have hpow : ((2 ^ d : Nat) : Int) * ((2 ^ (n - popcount T) : Nat) : Int) =
          ((2 ^ n : Nat) : Int) * ((2 ^ (d - popcount T) : Nat) : Int) := by
        have hnat : 2 ^ d * 2 ^ (n - popcount T) = 2 ^ n * 2 ^ (d - popcount T) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
          congr 1; omega
        exact_mod_cast hnat
      grind
    · simp [hsub]
  · simp [hTd]

theorem granularCoeff_gt_deg (n d : Nat) (c : List Bool → Int)
    (S : List Bool) (hS : S.length = n) (hgt : d < popcount S) :
    granularCoeff n d c S = 0 := by
  simp only [granularCoeff]
  have hz : sumOver (allBits n) (fun T =>
      if popcount T ≤ d ∧ subsetBits S T = true then c T * ((2 ^ (d - popcount T) : Nat) : Int) else 0) = 0 := by
    rw [sumOver_congr (allBits n) _ (fun _ => 0) (fun T hT => by
      have hfalse : ¬ (popcount T ≤ d ∧ subsetBits S T = true) := by
        intro ⟨hTd, hsub⟩
        have hle := subsetBits_popcount_le S T (by rw [hS, mem_allBits_length n T hT]) hsub
        omega
      simp [hfalse])]
    exact sumOver_zero _
  rw [hz, Int.mul_zero]

/-- **Theorem (`granular_parseval_cube`):**
    For any degree-≤ `d` Boolean function `g = evalPoly n d c` on `{0, 1}^n` (`d ≤ n`),
    the exact `2^d`-scaled integer Fourier coefficients `m_S = granularCoeff n d c S` satisfy
    `∑_{S ∈ {0,1}^n} m_S^2 = 2^d * m_{0^n}`. -/
theorem granular_parseval_cube (n d : Nat) (hdn : d ≤ n) (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits n, evalPoly n d c x = 0 ∨ evalPoly n d c x = 1) :
    sumOver (allBits n) (fun S => granularCoeff n d c S * granularCoeff n d c S) =
    ((2 ^ d : Nat) : Int) * granularCoeff n d c (List.replicate n false) := by
  have hp := parseval_bool n (evalPoly n d c) hbool
  have hpow_ne : (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) ≠ 0 := by
    have h1 : 0 < 2 ^ n := Nat.two_pow_pos n
    have h2 : (0 : Int) < ((2 ^ n : Nat) : Int) := by omega
    have h3 : (0 : Int) < ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := Int.mul_pos h2 h2
    omega
  have hmul : (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) *
      sumOver (allBits n) (fun S => granularCoeff n d c S * granularCoeff n d c S) =
      (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) *
      (((2 ^ d : Nat) : Int) * granularCoeff n d c (List.replicate n false)) := by
    have hlhs : (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) *
        sumOver (allBits n) (fun S => granularCoeff n d c S * granularCoeff n d c S) =
        (((2 ^ d : Nat) : Int) * ((2 ^ d : Nat) : Int)) *
        sumOver (allBits n) (fun S => walshH (evalPoly n d c) n S * walshH (evalPoly n d c) n S) := by
      rw [← sumOver_mul_left, ← sumOver_mul_left]
      apply sumOver_congr; intro S hS
      have hfg := granular_2d_fourier n d hdn c S (mem_allBits_length n S hS)
      grind
    rw [hlhs, hp]
    have h0 := granular_2d_fourier n d hdn c (List.replicate n false) (by simp)
    grind
  exact Int.eq_of_mul_eq_mul_left hpow_ne hmul

/-! ### Section 3: Level Sums, Hamming Layers, Granular Parseval Tangent & Sparse Lagrange–Farkas Duality -/

/-- Exact subset count: `#{S ∈ {0,1}^n : |S| = j ∧ S ⊆ T} = C(|T|, j)`. -/
theorem count_subsets_of (n j : Nat) (T : List Bool) (hT : T.length = n) :
    sumOver (allBits n) (fun S => if popcount S = j ∧ subsetBits S T = true then (1 : Int) else 0) =
    (choose (popcount T) j : Int) := by
  induction n generalizing j T with
  | zero =>
    cases T with
    | cons _ _ => simp at hT
    | nil =>
      cases j with
      | zero => simp [allBits, sumOver, popcount, subsetBits, choose]
      | succ _ => simp [allBits, sumOver, popcount, subsetBits, choose]
  | succ n ih =>
    cases T with
    | nil => simp at hT
    | cons t ts =>
      simp only [List.length_cons] at hT
      simp only [allBits, sumOver_append, sumOver_map]
      cases t with
      | false =>
        have h0 : sumOver (allBits n) (fun S =>
            if popcount (false :: S) = j ∧ subsetBits (false :: S) (false :: ts) = true then (1 : Int) else 0) =
            (choose (popcount ts) j : Int) := by
          have := ih j ts (by omega)
          rw [← this]; apply sumOver_congr; intro S _
          simp [popcount, subsetBits]
        have h1 : sumOver (allBits n) (fun S =>
            if popcount (true :: S) = j ∧ subsetBits (true :: S) (false :: ts) = true then (1 : Int) else 0) = 0 := by
          rw [sumOver_congr (allBits n) _ (fun _ => 0) (fun S _ => by simp [subsetBits])]
          exact sumOver_zero _
        rw [h0, h1, Int.add_zero]; rfl
      | true =>
        have h0 : sumOver (allBits n) (fun S =>
            if popcount (false :: S) = j ∧ subsetBits (false :: S) (true :: ts) = true then (1 : Int) else 0) =
            (choose (popcount ts) j : Int) := by
          have := ih j ts (by omega)
          rw [← this]; apply sumOver_congr; intro S _
          simp [popcount, subsetBits]
        cases j with
        | zero =>
          have h1 : sumOver (allBits n) (fun S =>
              if popcount (true :: S) = 0 ∧ subsetBits (true :: S) (true :: ts) = true then (1 : Int) else 0) = 0 := by
            rw [sumOver_congr (allBits n) _ (fun _ => 0) (fun S _ => by simp [popcount])]
            exact sumOver_zero _
          rw [h0, h1, Int.add_zero]; simp [popcount, choose_zero_right]
        | succ j' =>
          have h1 : sumOver (allBits n) (fun S =>
              if popcount (true :: S) = j' + 1 ∧ subsetBits (true :: S) (true :: ts) = true then (1 : Int) else 0) =
              (choose (popcount ts) j' : Int) := by
            have := ih j' ts (by omega)
            rw [← this]; apply sumOver_congr; intro S _
            simp [popcount, subsetBits]
          rw [h0, h1]
          simp only [popcount, choose]
          omega

/-- Exact superset count: `#{x ∈ {0,1}^n : |x| = k ∧ T ⊆ x} = C(n - |T|, k - |T|)` for `|T| ≤ k`, else `0`. -/
theorem count_supersets_of (n k : Nat) (T : List Bool) (hT : T.length = n) :
    sumOver (allBits n) (fun x => if popcount x = k then monom T x else 0) =
    if popcount T ≤ k then (choose (n - popcount T) (k - popcount T) : Int) else 0 := by
  induction n generalizing k T with
  | zero =>
    cases T with
    | cons _ _ => simp at hT
    | nil =>
      cases k with
      | zero => simp [allBits, sumOver, popcount, monom, subsetBits, choose]
      | succ _ => simp [allBits, sumOver, popcount, monom, choose]
  | succ n ih =>
    cases T with
    | nil => simp at hT
    | cons t ts =>
      simp only [List.length_cons] at hT
      simp only [allBits, sumOver_append, sumOver_map]
      have hpop : popcount ts ≤ n := by have := popcount_le_length ts; omega
      cases t with
      | false =>
        have h0 : sumOver (allBits n) (fun x => if popcount (false :: x) = k then monom (false :: ts) (false :: x) else 0) =
            if popcount ts ≤ k then (choose (n - popcount ts) (k - popcount ts) : Int) else 0 := by
          have := ih k ts (by omega)
          rw [← this]; apply sumOver_congr; intro x _
          simp [popcount, monom, subsetBits]
        cases k with
        | zero =>
          have h1 : sumOver (allBits n) (fun x => if popcount (true :: x) = 0 then monom (false :: ts) (true :: x) else 0) = 0 := by
            rw [sumOver_congr (allBits n) _ (fun _ => 0) (fun x _ => by simp [popcount])]
            exact sumOver_zero _
          rw [h0, h1, Int.add_zero]
          simp only [popcount]
          by_cases hp : popcount ts ≤ 0
          · have h0' : popcount ts = 0 := by omega
            simp [h0', choose_zero_right]
          · simp [hp]
        | succ k' =>
          have h1 : sumOver (allBits n) (fun x => if popcount (true :: x) = k' + 1 then monom (false :: ts) (true :: x) else 0) =
              if popcount ts ≤ k' then (choose (n - popcount ts) (k' - popcount ts) : Int) else 0 := by
            have := ih k' ts (by omega)
            rw [← this]; apply sumOver_congr; intro x _
            simp [popcount, monom, subsetBits]
          rw [h0, h1]
          simp only [popcount]
          by_cases hle1 : popcount ts ≤ k'
          · have hle2 : popcount ts ≤ k' + 1 := by omega
            simp only [hle1, hle2, ↓reduceIte]
            have hn : n + 1 - popcount ts = (n - popcount ts) + 1 := by omega
            have hk : k' + 1 - popcount ts = (k' - popcount ts) + 1 := by omega
            rw [hn, hk]; simp only [choose]; omega
          · by_cases hle2 : popcount ts ≤ k' + 1
            · have heq : popcount ts = k' + 1 := by omega
              simp only [hle1, hle2, ↓reduceIte, Int.add_zero]
              have hz : k' + 1 - popcount ts = 0 := by omega
              rw [hz, choose_zero_right, choose_zero_right]
            · simp [hle1, hle2]
      | true =>
        have h0 : sumOver (allBits n) (fun x => if popcount (false :: x) = k then monom (true :: ts) (false :: x) else 0) = 0 := by
          rw [sumOver_congr (allBits n) _ (fun _ => 0) (fun x _ => by simp [monom, subsetBits])]
          exact sumOver_zero _
        rw [h0, Int.zero_add]
        cases k with
        | zero =>
          have h1 : sumOver (allBits n) (fun x => if popcount (true :: x) = 0 then monom (true :: ts) (true :: x) else 0) = 0 := by
            rw [sumOver_congr (allBits n) _ (fun _ => 0) (fun x _ => by simp [popcount])]
            exact sumOver_zero _
          rw [h1]; simp [popcount]
        | succ k' =>
          have h1 : sumOver (allBits n) (fun x => if popcount (true :: x) = k' + 1 then monom (true :: ts) (true :: x) else 0) =
              if popcount ts ≤ k' then (choose (n - popcount ts) (k' - popcount ts) : Int) else 0 := by
            have := ih k' ts (by omega)
            rw [← this]; apply sumOver_congr; intro x _
            simp [popcount, monom, subsetBits]
          rw [h1]
          simp only [popcount]
          have hsubn : n + 1 - (popcount ts + 1) = n - popcount ts := by omega
          have hsubk : k' + 1 - (popcount ts + 1) = k' - popcount ts := by omega
          by_cases hle : popcount ts ≤ k'
          · have hle' : popcount ts + 1 ≤ k' + 1 := by omega
            simp [hle, hle', hsubn, hsubk]
          · have hle' : ¬ (popcount ts + 1 ≤ k' + 1) := by omega
            simp [hle, hle']

/-- Degree-`r` monomial coefficient sum `A_r = ∑_{|T|=r} c(T)`. -/
def levelA (n : Nat) (c : List Bool → Int) (r : Nat) : Int :=
  sumOver (allBits n) (fun T => if popcount T = r then c T else 0)

/-- Level-`j` scaled Fourier sum `S_j = ∑_{|S|=j} m_S = 2^d F_j`. -/
def levelS (n d : Nat) (c : List Bool → Int) (j : Nat) : Int :=
  sumOver (allBits n) (fun S => if popcount S = j then granularCoeff n d c S else 0)

/-- Level-`j` Hamming layer count `c_k = ∑_{|x|=k} g(x)`. -/
def layerC (n d : Nat) (c : List Bool → Int) (k : Nat) : Int :=
  sumOver (allBits n) (fun x => if popcount x = k then evalPoly n d c x else 0)

/-- Sum over `r = 0, 1, ..., m`. -/
def sumRange (m : Nat) (f : Nat → Int) : Int :=
  match m with
  | 0 => f 0
  | k + 1 => sumRange k f + f (k + 1)

theorem sumRange_congr (m : Nat) (f g : Nat → Int) (h : ∀ r ≤ m, f r = g r) :
    sumRange m f = sumRange m g := by
  induction m with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun r hr => h r (by omega)), h (k + 1) (Nat.le_refl _)]

theorem sumRange_add (m : Nat) (f g : Nat → Int) :
    sumRange m (fun r => f r + g r) = sumRange m f + sumRange m g := by
  induction m with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]; omega

theorem sumRange_mul_left (m : Nat) (a : Int) (f : Nat → Int) :
    sumRange m (fun r => a * f r) = a * sumRange m f := by
  induction m with
  | zero => rfl
  | succ k ih => simp [sumRange, ih, Int.mul_add]

theorem sumRange_mul_right (m : Nat) (a : Int) (f : Nat → Int) :
    sumRange m (fun r => f r * a) = sumRange m f * a := by
  induction m with
  | zero => rfl
  | succ k ih => simp [sumRange, ih, Int.add_mul]

theorem sumRange_le (m : Nat) (f g : Nat → Int) (h : ∀ r ≤ m, f r ≤ g r) :
    sumRange m f ≤ sumRange m g := by
  induction m with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun r hr => h r (by omega))
    have h2 := h (k + 1) (Nat.le_refl _)
    omega

theorem sumRange_swap_sumOver {α : Type} (L : List α) (m : Nat) (f : α → Nat → Int) :
    sumOver L (fun x => sumRange m (fun r => f x r)) =
    sumRange m (fun r => sumOver L (fun x => f x r)) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, sumOver_add, ih]

theorem sumRange_ite_eq (m v : Nat) (a : Int) :
    sumRange m (fun r => if v = r then a else 0) = if v ≤ m then a else 0 := by
  induction m with
  | zero =>
    by_cases hv : v = 0
    · simp [sumRange, hv]
    · have hle : ¬ (v ≤ 0) := by omega
      simp [sumRange, hv, hle]
  | succ k ih =>
    simp only [sumRange, ih]
    by_cases hv : v = k + 1
    · have h1 : ¬ (v ≤ k) := by omega
      have h2 : v ≤ k + 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      simp only [hv, ↓reduceIte]
      omega
    · by_cases hle : v ≤ k
      · have hle2 : v ≤ k + 1 := by omega
        simp only [hle, hv, hle2, ↓reduceIte]
        omega
      · have hle2 : ¬ (v ≤ k + 1) := by omega
        simp only [hle, hv, hle2, ↓reduceIte]
        omega

/-- Partitioning `sumOver (allBits n)` by `popcount` into `r = 0..n`. -/
theorem sumOver_allBits_by_popcount (n : Nat) (f : List Bool → Int) :
    sumOver (allBits n) f =
    sumRange n (fun r => sumOver (allBits n) (fun x => if popcount x = r then f x else 0)) := by
  rw [← sumRange_swap_sumOver]
  apply sumOver_congr; intro x hx
  have hle : popcount x ≤ n := by
    have := popcount_le_length x
    have := mem_allBits_length n x hx
    omega
  rw [sumRange_ite_eq n (popcount x) (f x)]
  simp [hle]

/-- **Theorem (`fourier_level_sum_eq`):**
    Exact upper-triangular binomial formula for the `2^d`-scaled level-`j` Fourier sum:
    `S_j = (-1)^j * ∑_{r=0}^d C(r, j) * 2^(d - r) * A_r`. -/
theorem fourier_level_sum_eq (n d j : Nat) (c : List Bool → Int) :
    levelS n d c j =
    signPow j * sumRange d (fun r => (choose r j : Int) * ((2 ^ (d - r) : Nat) : Int) * levelA n c r) := by
  simp only [levelS, granularCoeff]
  have h1 : sumOver (allBits n) (fun S =>
      if popcount S = j then
        signPow (popcount S) *
          sumOver (allBits n) (fun T =>
            if popcount T ≤ d ∧ subsetBits S T = true then c T * ((2 ^ (d - popcount T) : Nat) : Int) else 0)
      else 0) =
      signPow j * sumOver (allBits n) (fun S =>
        sumOver (allBits n) (fun T =>
          if popcount T ≤ d then
            (c T * ((2 ^ (d - popcount T) : Nat) : Int)) *
              (if popcount S = j ∧ subsetBits S T = true then (1 : Int) else 0)
          else 0)) := by
    rw [← sumOver_mul_left]
    apply sumOver_congr; intro S _
    by_cases hSj : popcount S = j
    · simp only [hSj, ↓reduceIte, true_and]
      congr 1
      apply sumOver_congr; intro T _
      by_cases hTd : popcount T ≤ d
      · by_cases hsub : subsetBits S T = true
        · simp [hTd, hsub]
        · simp [hTd, hsub]
      · simp [hTd]
    · simp only [hSj, ↓reduceIte, false_and]
      have hz : sumOver (allBits n) (fun T => if popcount T ≤ d then (c T * ((2 ^ (d - popcount T) : Nat) : Int)) * 0 else 0) = 0 := by
        rw [sumOver_congr (allBits n) _ (fun _ => 0) (fun T _ => by split <;> simp)]
        exact sumOver_zero _
      have hz' : sumOver (allBits n) (fun T => if popcount T ≤ d then (0 : Int) else 0) = 0 := by
        rw [sumOver_congr (allBits n) _ (fun _ => 0) (fun T _ => by split <;> rfl)]
        exact sumOver_zero _
      simp only [Int.mul_zero]
      rw [hz', Int.mul_zero]
  rw [h1, sumOver_swap]
  congr 1
  have h2 : sumOver (allBits n) (fun T =>
      sumOver (allBits n) (fun S =>
        if popcount T ≤ d then
          (c T * ((2 ^ (d - popcount T) : Nat) : Int)) *
            (if popcount S = j ∧ subsetBits S T = true then (1 : Int) else 0)
        else 0)) =
      sumOver (allBits n) (fun T =>
        if popcount T ≤ d then
          (choose (popcount T) j : Int) * ((2 ^ (d - popcount T) : Nat) : Int) * c T
        else 0) := by
    apply sumOver_congr; intro T hT
    by_cases hTd : popcount T ≤ d
    · simp only [hTd, ↓reduceIte]
      rw [sumOver_mul_left, count_subsets_of n j T (mem_allBits_length n T hT)]
      grind
    · simp only [hTd, ↓reduceIte]
      exact sumOver_zero _
  rw [h2]
  have h3 : sumOver (allBits n) (fun T =>
      if popcount T ≤ d then
        (choose (popcount T) j : Int) * ((2 ^ (d - popcount T) : Nat) : Int) * c T
      else 0) =
      sumOver (allBits n) (fun T =>
        sumRange d (fun r =>
          if popcount T = r then (choose r j : Int) * ((2 ^ (d - r) : Nat) : Int) * c T else 0)) := by
    apply sumOver_congr; intro T _
    have : sumRange d (fun r => if popcount T = r then (choose r j : Int) * ((2 ^ (d - r) : Nat) : Int) * c T else 0) =
        sumRange d (fun r => if popcount T = r then (choose (popcount T) j : Int) * ((2 ^ (d - popcount T) : Nat) : Int) * c T else 0) := by
      apply sumRange_congr; intro r _
      by_cases heq : popcount T = r
      · simp [heq]
      · simp [heq]
    rw [this, sumRange_ite_eq]
  rw [h3, sumRange_swap_sumOver]
  apply sumRange_congr; intro r _
  simp only [levelA, ← sumOver_mul_left]
  apply sumOver_congr; intro T _
  split <;> simp

/-- **Theorem (`hamming_layer_count_eq`):**
    Exact Newton-basis expansion of the Hamming-weight-`k` layer count:
    `c_k = ∑_{r=0}^d (if r ≤ k then C(n - r, k - r) * A_r else 0)`. -/
theorem hamming_layer_count_eq (n d k : Nat) (c : List Bool → Int) :
    layerC n d c k =
    sumRange d (fun r => if r ≤ k then (choose (n - r) (k - r) : Int) * levelA n c r else 0) := by
  simp only [layerC, evalPoly]
  have h1 : sumOver (allBits n) (fun x =>
      if popcount x = k then sumOver (allBits n) (fun T => if popcount T ≤ d then c T * monom T x else 0) else 0) =
      sumOver (allBits n) (fun x =>
        sumOver (allBits n) (fun T =>
          if popcount T ≤ d then c T * (if popcount x = k then monom T x else 0) else 0)) := by
    apply sumOver_congr; intro x _
    by_cases hxk : popcount x = k
    · simp only [hxk, ↓reduceIte]
    · simp only [hxk, ↓reduceIte]
      rw [sumOver_congr (allBits n) _ (fun _ => 0) (fun T _ => by split <;> simp)]
      exact (sumOver_zero _).symm
  rw [h1, sumOver_swap]
  have h2 : sumOver (allBits n) (fun T =>
      sumOver (allBits n) (fun x =>
        if popcount T ≤ d then c T * (if popcount x = k then monom T x else 0) else 0)) =
      sumOver (allBits n) (fun T =>
        if popcount T ≤ d then
          (if popcount T ≤ k then (choose (n - popcount T) (k - popcount T) : Int) * c T else 0)
        else 0) := by
    apply sumOver_congr; intro T hT
    by_cases hTd : popcount T ≤ d
    · simp only [hTd, ↓reduceIte]
      rw [sumOver_mul_left, count_supersets_of n k T (mem_allBits_length n T hT)]
      split <;> grind
    · simp only [hTd, ↓reduceIte]
      exact sumOver_zero _
  rw [h2]
  have h3 : sumOver (allBits n) (fun T =>
      if popcount T ≤ d then
        (if popcount T ≤ k then (choose (n - popcount T) (k - popcount T) : Int) * c T else 0)
      else 0) =
      sumOver (allBits n) (fun T =>
        sumRange d (fun r =>
          if popcount T = r then
            (if r ≤ k then (choose (n - r) (k - r) : Int) * c T else 0)
          else 0)) := by
    apply sumOver_congr; intro T _
    have : sumRange d (fun r =>
        if popcount T = r then (if r ≤ k then (choose (n - r) (k - r) : Int) * c T else 0) else 0) =
        sumRange d (fun r =>
        if popcount T = r then (if popcount T ≤ k then (choose (n - popcount T) (k - popcount T) : Int) * c T else 0) else 0) := by
      apply sumRange_congr; intro r _
      by_cases heq : popcount T = r
      · simp [heq]
      · simp [heq]
    rw [this, sumRange_ite_eq]
  rw [h3, sumRange_swap_sumOver]
  apply sumRange_congr; intro r _
  by_cases hrk : r ≤ k
  · simp only [hrk, ↓reduceIte, levelA, ← sumOver_mul_left]
    apply sumOver_congr; intro T _
    split <;> simp
  · simp only [hrk, ↓reduceIte]
    rw [sumOver_congr (allBits n) _ (fun _ => 0) (fun T _ => by split <;> rfl)]
    exact sumOver_zero _

/-- Helper: `sumOver L (fun S => if P S then f S else 0)` vs `listSum` on filtered list. -/
theorem sumOver_filter_eq_listSum {α : Type} (L : List α) (P : α → Bool) (f : α → Int) :
    sumOver L (fun x => if P x then f x else 0) = listSum ((L.filter P).map f) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOver, List.filter_cons]
    cases hPx : P x <;> simp [listSum, ih]

theorem sumOver_filter_sq_eq_listSumSq {α : Type} (L : List α) (P : α → Bool) (f : α → Int) :
    sumOver L (fun x => if P x then f x * f x else 0) = listSumSq ((L.filter P).map f) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOver, List.filter_cons]
    cases hPx : P x <;> simp [listSumSq, ih]

theorem sumOver_filter_sq_ge_abs {α : Type} (L : List α) (P : α → Bool) (f : α → Int) :
    ((sumOver L (fun x => if P x then f x else 0)).natAbs : Int) ≤
    sumOver L (fun x => if P x then f x * f x else 0) := by
  rw [sumOver_filter_eq_listSum, sumOver_filter_sq_eq_listSumSq]
  exact list_sum_sq_ge_abs_sum _

theorem replicate_false_mem_allBits (n : Nat) : List.replicate n false ∈ allBits n := by
  induction n with
  | zero => simp [allBits]
  | succ n ih =>
    simp only [List.replicate, allBits, List.mem_append, List.mem_map]
    left; exact ⟨List.replicate n false, ih, rfl⟩

theorem popcount_zero_iff_replicate (n : Nat) (S : List Bool) (hlen : S.length = n) :
    popcount S = 0 ↔ List.replicate n false = S := by
  induction n generalizing S with
  | zero =>
    cases S with
    | nil => simp [popcount]
    | cons _ _ => simp at hlen
  | succ n ih =>
    cases S with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons] at hlen
      cases a with
      | false =>
        simp only [popcount, List.replicate, List.cons.injEq, true_and]
        exact ih as (by omega)
      | true =>
        simp [popcount, List.replicate]

theorem sumRange_mono_nonneg (d n : Nat) (hdn : d ≤ n) (f : Nat → Int) (hnn : ∀ j, 0 ≤ f j) :
    sumRange d f ≤ sumRange n f := by
  induction n with
  | zero =>
    have hd0 : d = 0 := by omega
    subst hd0; omega
  | succ k ih =>
    by_cases hdk : d ≤ k
    · simp only [sumRange]
      have h1 := ih hdk
      have h2 := hnn (k + 1)
      omega
    · have hdeq : d = k + 1 := by omega
      subst hdeq; omega

theorem sumRange_split_zero (d : Nat) (a : Int) (f : Nat → Int) :
    a + sumRange d (fun j => if j = 0 then 0 else f j) =
    sumRange d (fun j => if j = 0 then a else f j) := by
  induction d with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have hne : k + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    omega

/-- Helper: `levelS n d c 0 = granularCoeff n d c (List.replicate n false)`. -/
theorem levelS_zero_eq (n d : Nat) (c : List Bool → Int) :
    levelS n d c 0 = granularCoeff n d c (List.replicate n false) := by
  simp only [levelS]
  rw [sumOver_congr (allBits n) _ (fun S => if List.replicate n false = S then granularCoeff n d c S else 0)
        (fun S hS => by
          have hiff := popcount_zero_iff_replicate n S (mem_allBits_length n S hS)
          by_cases hp : popcount S = 0
          · simp [hp, hiff.mp hp]
          · have hne : List.replicate n false ≠ S := fun h => hp (hiff.mpr h)
            simp [hp, hne])]
  exact sumOver_ite_eq (allBits n) (List.replicate n false) (granularCoeff n d c) (allBits_nodup n)
    (replicate_false_mem_allBits n)

/-- **Theorem (`granular_parseval_linear_cube` — The `2^d`-Granular Parseval Inequality on `{0,1}^n`):**
    For ANY degree-≤ `d` Boolean function `g = evalPoly n d c` on `{0, 1}^n` (`d ≤ n`),
    `S_0^2 + ∑_{j=1}^d |S_j| ≤ 2^d * S_0`. -/
theorem granular_parseval_linear_cube (n d : Nat) (hdn : d ≤ n) (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits n, evalPoly n d c x = 0 ∨ evalPoly n d c x = 1) :
    levelS n d c 0 * levelS n d c 0 +
      sumRange d (fun j => if j = 0 then 0 else ((levelS n d c j).natAbs : Int)) ≤
    ((2 ^ d : Nat) : Int) * levelS n d c 0 := by
  have hparseval := granular_parseval_cube n d hdn c hbool
  rw [← levelS_zero_eq n d c] at hparseval
  rw [← hparseval]
  rw [sumOver_allBits_by_popcount n (fun S => granularCoeff n d c S * granularCoeff n d c S)]
  have hge_d : sumRange d (fun j => sumOver (allBits n) (fun S => if popcount S = j then granularCoeff n d c S * granularCoeff n d c S else 0)) ≤
      sumRange n (fun j => sumOver (allBits n) (fun S => if popcount S = j then granularCoeff n d c S * granularCoeff n d c S else 0)) := by
    apply sumRange_mono_nonneg d n hdn
    intro j
    have : (0 : Int) = sumOver (allBits n) (fun _ => 0) := (sumOver_zero _).symm
    rw [this]
    apply sumOver_le_sumOver; intro S _
    split
    · exact int_sq_nonneg _
    · omega
  have h0eq : sumOver (allBits n) (fun S => if popcount S = 0 then granularCoeff n d c S * granularCoeff n d c S else 0) =
      levelS n d c 0 * levelS n d c 0 := by
    rw [levelS_zero_eq]
    rw [sumOver_congr (allBits n) _ (fun S => if List.replicate n false = S then granularCoeff n d c S * granularCoeff n d c S else 0)
          (fun S hS => by
            have hiff := popcount_zero_iff_replicate n S (mem_allBits_length n S hS)
            by_cases hp : popcount S = 0
            · simp [hp, hiff.mp hp]
            · have hne : List.replicate n false ≠ S := fun h => hp (hiff.mpr h)
              simp [hp, hne])]
    exact sumOver_ite_eq (allBits n) (List.replicate n false)
      (fun S => granularCoeff n d c S * granularCoeff n d c S) (allBits_nodup n)
      (replicate_false_mem_allBits n)
  have hbound : levelS n d c 0 * levelS n d c 0 +
      sumRange d (fun j => if j = 0 then 0 else ((levelS n d c j).natAbs : Int)) ≤
      sumRange d (fun j => sumOver (allBits n) (fun S => if popcount S = j then granularCoeff n d c S * granularCoeff n d c S else 0)) := by
    rw [sumRange_split_zero]
    apply sumRange_le; intro j _
    by_cases hj : j = 0
    · subst hj; simp [h0eq]
    · simp only [hj, ↓reduceIte, levelS]
      have hfilt := sumOver_filter_sq_ge_abs (allBits n) (fun S => popcount S == j) (granularCoeff n d c)
      have hc1 : sumOver (allBits n) (fun S => if (popcount S == j) = true then granularCoeff n d c S else 0) =
          sumOver (allBits n) (fun S => if popcount S = j then granularCoeff n d c S else 0) := by
        apply sumOver_congr; intro S _; simp
      have hc2 : sumOver (allBits n) (fun S => if (popcount S == j) = true then granularCoeff n d c S * granularCoeff n d c S else 0) =
          sumOver (allBits n) (fun S => if popcount S = j then granularCoeff n d c S * granularCoeff n d c S else 0) := by
        apply sumOver_congr; intro S _; simp
      rw [hc1, hc2] at hfilt
      exact hfilt
  omega

/-- **Theorem (`granular_parseval_tangent_cube`):**
    Cleared-denominator integer tangent form of `2^d`-Granular Parseval for ANY rational
    `t_0 = p0 / q0` (`q0 > 0`) and ANY rational multipliers `σ_j = sig j / denSig`
    with `|sig j| ≤ denSig` (`denSig > 0`):
    `denSig * (2*p0*q0 - q0^2) * 2^d * S_0 + q0^2 * ∑_{j=1}^d sig(j) * S_j ≤ denSig * p0^2 * 4^d`. -/
theorem granular_parseval_tangent_cube (n d : Nat) (hdn : d ≤ n) (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits n, evalPoly n d c x = 0 ∨ evalPoly n d c x = 1)
    (p0 q0 denSig : Int) (_hq0 : 0 < q0) (hden : 0 < denSig)
    (sig : Nat → Int) (hsig : ∀ j, 1 ≤ j → j ≤ d → -denSig ≤ sig j ∧ sig j ≤ denSig) :
    denSig * (2 * p0 * q0 - q0 * q0) * ((2 ^ d : Nat) : Int) * levelS n d c 0 +
      q0 * q0 * sumRange d (fun j => if j = 0 then 0 else sig j * levelS n d c j) ≤
    denSig * (p0 * p0) * (((2 ^ d : Nat) : Int) * ((2 ^ d : Nat) : Int)) := by
  have hgp := granular_parseval_linear_cube n d hdn c hbool
  have hqt := quad_tangent_int (levelS n d c 0) p0 q0 ((2 ^ d : Nat) : Int)
  have hqsq : 0 ≤ q0 * q0 := int_sq_nonneg q0
  have hqden : 0 ≤ denSig * (q0 * q0) := Int.mul_nonneg (by omega) hqsq
  have hsig_le : sumRange d (fun j => if j = 0 then 0 else sig j * levelS n d c j) ≤
      denSig * sumRange d (fun j => if j = 0 then 0 else ((levelS n d c j).natAbs : Int)) := by
    rw [← sumRange_mul_left]
    apply sumRange_le; intro j hjd
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      have ⟨hlo, hhi⟩ := hsig j (by omega) hjd
      by_cases hS : 0 ≤ levelS n d c j
      · have habs : ((levelS n d c j).natAbs : Int) = levelS n d c j := Int.natAbs_of_nonneg hS
        rw [habs]
        exact Int.mul_le_mul_of_nonneg_right hhi hS
      · have hSneg : 0 ≤ -(levelS n d c j) := by omega
        have habs : ((levelS n d c j).natAbs : Int) = -(levelS n d c j) := by omega
        rw [habs]
        have h1 : (-sig j) * (-(levelS n d c j)) ≤ denSig * (-(levelS n d c j)) :=
          Int.mul_le_mul_of_nonneg_right (by omega) hSneg
        have h2 : (-sig j) * (-(levelS n d c j)) = sig j * levelS n d c j := Int.neg_mul_neg _ _
        omega
  have hstep1 : q0 * q0 * sumRange d (fun j => if j = 0 then 0 else sig j * levelS n d c j) ≤
      denSig * (q0 * q0) * sumRange d (fun j => if j = 0 then 0 else ((levelS n d c j).natAbs : Int)) := by
    have := Int.mul_le_mul_of_nonneg_left hsig_le hqsq
    grind
  have hstep2 : denSig * (q0 * q0) *
      (levelS n d c 0 * levelS n d c 0 +
        sumRange d (fun j => if j = 0 then 0 else ((levelS n d c j).natAbs : Int))) ≤
      denSig * (q0 * q0) * (((2 ^ d : Nat) : Int) * levelS n d c 0) :=
    Int.mul_le_mul_of_nonneg_left hgp hqden
  have hstep3 : denSig * (2 * p0 * q0 * ((2 ^ d : Nat) : Int) * levelS n d c 0 -
      p0 * p0 * (((2 ^ d : Nat) : Int) * ((2 ^ d : Nat) : Int))) ≤
      denSig * (q0 * q0 * (levelS n d c 0 * levelS n d c 0)) :=
    Int.mul_le_mul_of_nonneg_left hqt (by omega)
  grind

/-! ### Section 4: Master Sparse `(d+1)`-Node Lagrange–Farkas Duality Theorem -/

/-- Exact product `∏_{m=0}^M C(n, m)` used purely algebraically as a common multiple of all `C(n, k)`. -/
def prodChooseUp (n : Nat) : Nat → Nat
  | 0 => choose n 0
  | m + 1 => prodChooseUp n m * choose n (m + 1)

theorem prodChooseUp_pos (n m : Nat) (hm : m ≤ n) : 0 < prodChooseUp n m := by
  induction m with
  | zero => simp [prodChooseUp, choose_zero_right]
  | succ k ih =>
    simp only [prodChooseUp]
    exact Nat.mul_pos (ih (by omega)) (choose_pos n (k + 1) hm)

theorem choose_dvd_prodChooseUp (n m k : Nat) (hkm : k ≤ m) : choose n k ∣ prodChooseUp n m := by
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; exact Nat.dvd_refl _
  | succ j ih =>
    simp only [prodChooseUp]
    by_cases hkj : k ≤ j
    · exact Nat.dvd_mul_right_of_dvd (ih hkj) _
    · have hkeq : k = j + 1 := by omega
      subst hkeq
      exact Nat.dvd_mul_left _ _

theorem choose_div_absorb (n k r : Nat) (hrk : r ≤ k) (hkn : k ≤ n) :
    (((prodChooseUp n n / choose n k : Nat) : Int) * (choose (n - r) (k - r) : Int)) =
    (((prodChooseUp n n / choose n r : Nat) : Int) * (choose k r : Int)) := by
  have hdvd_k : choose n k ∣ prodChooseUp n n := choose_dvd_prodChooseUp n n k hkn
  have hdvd_r : choose n r ∣ prodChooseUp n n := choose_dvd_prodChooseUp n n r (by omega)
  have hpos_k : 0 < choose n k := choose_pos n k hkn
  have hpos_r : 0 < choose n r := choose_pos n r (by omega)
  have hnat : (prodChooseUp n n / choose n k) * choose (n - r) (k - r) =
      (prodChooseUp n n / choose n r) * choose k r := by
    have hmul : (choose n k * choose n r) * ((prodChooseUp n n / choose n k) * choose (n - r) (k - r)) =
        (choose n k * choose n r) * ((prodChooseUp n n / choose n r) * choose k r) := by
      have hk_cancel : (prodChooseUp n n / choose n k) * choose n k = prodChooseUp n n :=
        Nat.div_mul_cancel hdvd_k
      have hr_cancel : (prodChooseUp n n / choose n r) * choose n r = prodChooseUp n n :=
        Nat.div_mul_cancel hdvd_r
      have habs := choose_mul_choose n k r hrk hkn
      calc
        (choose n k * choose n r) * ((prodChooseUp n n / choose n k) * choose (n - r) (k - r))
          = ((prodChooseUp n n / choose n k) * choose n k) * (choose n r * choose (n - r) (k - r)) := by
            grind
        _ = prodChooseUp n n * (choose n k * choose k r) := by
            rw [hk_cancel, ← habs]
        _ = ((prodChooseUp n n / choose n r) * choose n r) * (choose n k * choose k r) := by
            rw [hr_cancel]
        _ = (choose n k * choose n r) * ((prodChooseUp n n / choose n r) * choose k r) := by
            grind
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpos_k hpos_r) hmul
  exact_mod_cast hnat

theorem count_weight_k (n k : Nat) :
    sumOver (allBits n) (fun x => if popcount x = k then (1 : Int) else 0) = (choose n k : Int) := by
  have hpop0 : popcount (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ m ih => simp [List.replicate, popcount, ih]
  have h := count_supersets_of n k (List.replicate n false) (by simp)
  have hmon : ∀ x ∈ allBits n, monom (List.replicate n false) x = 1 := by
    intro x hx
    have hlen := mem_allBits_length n x hx
    clear h hpop0 hx
    induction n generalizing x with
    | zero => cases x with | nil => rfl | cons _ _ => simp at hlen
    | succ m ih =>
      cases x with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.length_cons] at hlen
        have hrec := ih bs (by omega)
        simp only [monom, List.replicate, subsetBits, Bool.not_false, Bool.true_or, Bool.true_and] at hrec ⊢
        exact hrec
  rw [sumOver_congr (allBits n) _ (fun x => if popcount x = k then monom (List.replicate n false) x else 0)
        (fun x hx => by by_cases hk : popcount x = k <;> simp [hk, hmon x hx])]
  rw [h, hpop0]
  simp

theorem layerC_bounds (n d k : Nat) (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits n, evalPoly n d c x = 0 ∨ evalPoly n d c x = 1) :
    0 ≤ layerC n d c k ∧ layerC n d c k ≤ (choose n k : Int) := by
  constructor
  · have hz : (0 : Int) = sumOver (allBits n) (fun _ => 0) := (sumOver_zero _).symm
    rw [hz]; simp only [layerC]
    apply sumOver_le_sumOver; intro x hx
    rcases hbool x hx with h0 | h1 <;> split <;> omega
  · rw [← count_weight_k n k]; simp only [layerC]
    apply sumOver_le_sumOver; intro x hx
    rcases hbool x hx with h0 | h1 <;> split <;> omega

theorem layerC_zero_eq (n d : Nat) (c : List Bool → Int)
    (h0 : ∀ x ∈ allBits n, popcount x = 0 → evalPoly n d c x = 0) :
    layerC n d c 0 = 0 := by
  simp only [layerC]
  rw [sumOver_congr (allBits n) _ (fun _ => 0) (fun x hx => by
    by_cases hp : popcount x = 0
    · simp [hp, h0 x hx hp]
    · simp [hp])]
  exact sumOver_zero _

theorem layerC_one_eq (n d : Nat) (c : List Bool → Int)
    (h1 : ∀ x ∈ allBits n, popcount x = 1 → evalPoly n d c x = 1) :
    layerC n d c 1 = (choose n 1 : Int) := by
  rw [← count_weight_k n 1]; simp only [layerC]
  apply sumOver_congr; intro x hx
  by_cases hp : popcount x = 1
  · simp [hp, h1 x hx hp]
  · simp [hp]

/-- Sparse `(d+1)`-node exact integer Lagrange–Farkas certificate. -/
structure DualCert where
  n : Nat
  d : Nat
  p0 : Int
  q0 : Int
  denSig : Int
  sig : List Int             -- length `d`, 1-indexed via `sigAt`
  denW : Int                 -- common positive denominator `D_w` of weights `w_k`
  weights : List (Nat × Int) -- `(k, num_k)` with `w_k = num_k / denW`

def sigAt (sig : List Int) (j : Nat) : Int :=
  match j with
  | 0 => 0
  | j' + 1 => sig.getD j' 0

def farkasLB (W : List (Nat × Int)) : Int :=
  sumOver W (fun p => if p.1 = 1 then p.2 else if 2 ≤ p.1 ∧ p.2 < 0 then p.2 else 0)

def momentLHS (cert : DualCert) (r : Nat) : Int :=
  cert.q0 * cert.q0 * cert.denSig * ((2 ^ (cert.d + r) : Nat) : Int) *
    sumOver cert.weights (fun p => p.2 * (choose p.1 r : Int))

def momentRHS (cert : DualCert) (r : Nat) : Int :=
  cert.denW * (choose cert.n r : Int) *
    (cert.denSig * (2 * cert.p0 * cert.q0 - cert.q0 * cert.q0) * ((2 ^ cert.d : Nat) : Int) +
      cert.q0 * cert.q0 * sumRange cert.d (fun j =>
        if j = 0 then 0 else sigAt cert.sig j * signPow j * (choose r j : Int)))

def allRange (m : Nat) (P : Nat → Bool) : Bool :=
  match m with
  | 0 => P 0
  | k + 1 => allRange k P && P (k + 1)

theorem allRange_true_iff (m : Nat) (P : Nat → Bool) :
    allRange m P = true ↔ ∀ r ≤ m, P r = true := by
  induction m with
  | zero =>
    constructor
    · intro h r hr; have hr0 : r = 0 := by omega
      rw [hr0]; exact h
    · intro h; exact h 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h1, h2⟩ r hr
      by_cases hrk : r ≤ k
      · exact h1 r hrk
      · have hreq : r = k + 1 := by omega
        subst hreq; exact h2
    · intro h
      exact ⟨fun r hr => h r (by omega), h (k + 1) (Nat.le_refl _)⟩

/-- Decidable kernel certificate checker (ZERO floats, pure exact `Int` arithmetic). -/
def checkCert (cert : DualCert) : Bool :=
  decide (cert.d ≤ cert.n) &&
  decide (0 < cert.q0) &&
  decide (0 < cert.denSig) &&
  decide (0 < cert.denW) &&
  cert.weights.all (fun p => decide (p.1 ≤ cert.n)) &&
  allRange cert.d (fun j =>
    if j = 0 then true else decide (-cert.denSig ≤ sigAt cert.sig j ∧ sigAt cert.sig j ≤ cert.denSig)) &&
  allRange cert.d (fun r => decide (momentLHS cert r = momentRHS cert r)) &&
  decide (cert.denW * (cert.p0 * cert.p0) < cert.q0 * cert.q0 * farkasLB cert.weights)

theorem sumRange_swap_sumRange (m1 m2 : Nat) (f : Nat → Nat → Int) :
    sumRange m1 (fun r => sumRange m2 (fun j => f r j)) =
    sumRange m2 (fun j => sumRange m1 (fun r => f r j)) := by
  induction m1 with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih, ← sumRange_add]

/-- **MASTER THEOREM (`lagrange_farkas_contradiction`):**
    If a sparse exact integer dual certificate passes `checkCert cert = true`, then
    NO degree-≤ `cert.d` Boolean function `g = evalPoly cert.n cert.d c` on `{0, 1}^{cert.n}`
    can satisfy `g(0) = 0` and `g(e_i) = 1` for all `i ∈ [cert.n]`.
    Consequently, `bs(f) ≤ cert.n - 1` for every degree-≤ `cert.d` Boolean function `f`. -/
theorem lagrange_farkas_contradiction (cert : DualCert) (hcert : checkCert cert = true)
    (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits cert.n, evalPoly cert.n cert.d c x = 0 ∨ evalPoly cert.n cert.d c x = 1)
    (h0 : ∀ x ∈ allBits cert.n, popcount x = 0 → evalPoly cert.n cert.d c x = 0)
    (h1 : ∀ x ∈ allBits cert.n, popcount x = 1 → evalPoly cert.n cert.d c x = 1) :
    False := by
  -- Unpack all 8 boolean checks from `hcert`
  simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨hdn, hq0⟩, hdenSig⟩, hdenW⟩, hWle⟩, hsigB⟩, hmomB⟩, hfarkas⟩
  have hWle' : ∀ p ∈ cert.weights, p.1 ≤ cert.n := by
    intro p hp
    have := List.all_eq_true.mp hWle p hp
    simpa using this
  have hsig : ∀ j, 1 ≤ j → j ≤ cert.d → -cert.denSig ≤ sigAt cert.sig j ∧ sigAt cert.sig j ≤ cert.denSig := by
    intro j hj1 hjd
    have h := (allRange_true_iff cert.d _).mp hsigB j hjd
    have hne : j ≠ 0 := by omega
    simp only [hne, ↓reduceIte, decide_eq_true_eq] at h
    exact h
  have hmom : ∀ r ≤ cert.d, momentLHS cert r = momentRHS cert r := by
    intro r hrd
    have h := (allRange_true_iff cert.d _).mp hmomB r hrd
    simpa using h
  -- Common positive multiple `L = prodChooseUp n n`
  let L : Nat := prodChooseUp cert.n cert.n
  have hLpos : 0 < L := prodChooseUp_pos cert.n cert.n (Nat.le_refl _)
  -- Multiply `momentLHS r = momentRHS r` by `2^(d - r) * (L / C(n, r)) * A_r` and sum over `r = 0..d`
  have hsum_eq :
      sumRange cert.d (fun r =>
        ((2 ^ (cert.d - r) : Nat) : Int) * ((L / choose cert.n r : Nat) : Int) *
          levelA cert.n c r * momentLHS cert r) =
      sumRange cert.d (fun r =>
        ((2 ^ (cert.d - r) : Nat) : Int) * ((L / choose cert.n r : Nat) : Int) *
          levelA cert.n c r * momentRHS cert r) := by
    apply sumRange_congr; intro r hrd
    rw [hmom r hrd]
  -- Step A: Simplify LHS to `q0^2 * denSig * 4^d * ∑_{(k, w) ∈ W} w * ((L / C(n, k)) * c_k)`
  have hlhs_eq :
      sumRange cert.d (fun r =>
        ((2 ^ (cert.d - r) : Nat) : Int) * ((L / choose cert.n r : Nat) : Int) *
          levelA cert.n c r * momentLHS cert r) =
      cert.q0 * cert.q0 * cert.denSig * (((2 ^ cert.d : Nat) : Int) * ((2 ^ cert.d : Nat) : Int)) *
        sumOver cert.weights (fun p => p.2 * (((L / choose cert.n p.1 : Nat) : Int) * layerC cert.n cert.d c p.1)) := by
    have h1 : sumRange cert.d (fun r =>
        ((2 ^ (cert.d - r) : Nat) : Int) * ((L / choose cert.n r : Nat) : Int) *
          levelA cert.n c r * momentLHS cert r) =
        cert.q0 * cert.q0 * cert.denSig * (((2 ^ cert.d : Nat) : Int) * ((2 ^ cert.d : Nat) : Int)) *
        sumRange cert.d (fun r =>
          sumOver cert.weights (fun p =>
            p.2 * (((L / choose cert.n r : Nat) : Int) * (choose p.1 r : Int) * levelA cert.n c r))) := by
      rw [← sumRange_mul_left]
      apply sumRange_congr; intro r hrd
      simp only [momentLHS]
      have hpow : ((2 ^ (cert.d - r) : Nat) : Int) * ((2 ^ (cert.d + r) : Nat) : Int) =
          ((2 ^ cert.d : Nat) : Int) * ((2 ^ cert.d : Nat) : Int) := by
        have hnat : 2 ^ (cert.d - r) * 2 ^ (cert.d + r) = 2 ^ cert.d * 2 ^ cert.d := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        exact_mod_cast hnat
      rw [← sumOver_mul_left, ← sumOver_mul_left, ← sumOver_mul_left]
      apply sumOver_congr; intro p _
      grind
    rw [h1]; congr 1
    rw [← sumRange_swap_sumOver]
    apply sumOver_congr; intro p hp
    rw [hamming_layer_count_eq cert.n cert.d p.1 c, ← sumRange_mul_left, ← sumRange_mul_left]
    apply sumRange_congr; intro r hrd
    have hkn : p.1 ≤ cert.n := hWle' p hp
    by_cases hrk : r ≤ p.1
    · simp only [hrk, ↓reduceIte]
      have habs := choose_div_absorb cert.n p.1 r hrk hkn
      grind
    · simp only [hrk, ↓reduceIte]
      have hcz : choose p.1 r = 0 := choose_gt p.1 r (by omega)
      simp [hcz]
  -- Step B: Lower-bound LHS using `c_0 = 0`, `c_1 = n`, and `0 ≤ c_k ≤ C(n, k)`
  have hlhs_lb :
      cert.q0 * cert.q0 * cert.denSig * (((2 ^ cert.d : Nat) : Int) * ((2 ^ cert.d : Nat) : Int)) *
        ((L : Int) * farkasLB cert.weights) ≤
      cert.q0 * cert.q0 * cert.denSig * (((2 ^ cert.d : Nat) : Int) * ((2 ^ cert.d : Nat) : Int)) *
        sumOver cert.weights (fun p => p.2 * (((L / choose cert.n p.1 : Nat) : Int) * layerC cert.n cert.d c p.1)) := by
    have hfac_nn : 0 ≤ cert.q0 * cert.q0 * cert.denSig * (((2 ^ cert.d : Nat) : Int) * ((2 ^ cert.d : Nat) : Int)) := by
      have hqsq : 0 ≤ cert.q0 * cert.q0 := int_sq_nonneg cert.q0
      have hpow : 0 ≤ ((2 ^ cert.d : Nat) : Int) * ((2 ^ cert.d : Nat) : Int) := int_sq_nonneg _
      exact Int.mul_nonneg (Int.mul_nonneg hqsq (by omega)) hpow
    apply Int.mul_le_mul_of_nonneg_left _ hfac_nn
    simp only [farkasLB, ← sumOver_mul_left]
    apply sumOver_le_sumOver; intro p hp
    have hkn : p.1 ≤ cert.n := hWle' p hp
    have hdvd : choose cert.n p.1 ∣ L := choose_dvd_prodChooseUp cert.n cert.n p.1 hkn
    have hmulL : ((L / choose cert.n p.1 : Nat) : Int) * (choose cert.n p.1 : Int) = (L : Int) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    by_cases hp0 : p.1 = 0
    · have hne1 : p.1 ≠ 1 := by omega
      have hnot2 : ¬ (2 ≤ p.1 ∧ p.2 < 0) := by omega
      simp only [hne1, hnot2, ↓reduceIte, Int.mul_zero]
      rw [hp0, layerC_zero_eq cert.n cert.d c h0]
      simp
    · by_cases hp1 : p.1 = 1
      · simp only [hp1, ↓reduceIte]
        have h1eq := layerC_one_eq cert.n cert.d c h1
        rw [hp1] at hmulL
        rw [h1eq, hmulL]
        exact Int.le_of_eq (Int.mul_comm _ _)
      · have hge2 : 2 ≤ p.1 := by omega
        have ⟨hc_lo, hc_hi⟩ := layerC_bounds cert.n cert.d p.1 c hbool
        have hdiv_nn : (0 : Int) ≤ ((L / choose cert.n p.1 : Nat) : Int) := Int.natCast_nonneg _
        have hpk_lo : 0 ≤ ((L / choose cert.n p.1 : Nat) : Int) * layerC cert.n cert.d c p.1 :=
          Int.mul_nonneg hdiv_nn hc_lo
        have hpk_hi : ((L / choose cert.n p.1 : Nat) : Int) * layerC cert.n cert.d c p.1 ≤ (L : Int) := by
          rw [← hmulL]
          exact Int.mul_le_mul_of_nonneg_left hc_hi hdiv_nn
        by_cases hwneg : p.2 < 0
        · simp only [hp1, hge2, hwneg, and_self, ↓reduceIte]
          have hneg : 0 ≤ -p.2 := by omega
          have h1 := Int.mul_le_mul_of_nonneg_left hpk_hi hneg
          grind
        · simp only [hp1, hge2, hwneg, and_false, ↓reduceIte, Int.mul_zero]
          exact Int.mul_nonneg (by omega) hpk_lo
  -- Step C: Simplify RHS to `denW * L * (denSig * (2*p0*q0 - q0^2) * 2^d * S_0 + q0^2 * ∑_{j=1}^d sig_j * S_j)`
  have hrhs_eq :
      sumRange cert.d (fun r =>
        ((2 ^ (cert.d - r) : Nat) : Int) * ((L / choose cert.n r : Nat) : Int) *
          levelA cert.n c r * momentRHS cert r) =
      cert.denW * (L : Int) *
        (cert.denSig * (2 * cert.p0 * cert.q0 - cert.q0 * cert.q0) * ((2 ^ cert.d : Nat) : Int) * levelS cert.n cert.d c 0 +
          cert.q0 * cert.q0 * sumRange cert.d (fun j => if j = 0 then 0 else sigAt cert.sig j * levelS cert.n cert.d c j)) := by
    have hsplit : sumRange cert.d (fun r =>
        ((2 ^ (cert.d - r) : Nat) : Int) * ((L / choose cert.n r : Nat) : Int) *
          levelA cert.n c r * momentRHS cert r) =
        cert.denW * (L : Int) *
        (cert.denSig * (2 * cert.p0 * cert.q0 - cert.q0 * cert.q0) * ((2 ^ cert.d : Nat) : Int) *
          sumRange cert.d (fun r => ((2 ^ (cert.d - r) : Nat) : Int) * levelA cert.n c r) +
         cert.q0 * cert.q0 *
          sumRange cert.d (fun r =>
            sumRange cert.d (fun j =>
              if j = 0 then 0 else sigAt cert.sig j * signPow j *
                ((choose r j : Int) * ((2 ^ (cert.d - r) : Nat) : Int) * levelA cert.n c r)))) := by
      rw [Int.mul_add, ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_mul_left, ← sumRange_add]
      apply sumRange_congr; intro r hrd
      simp only [momentRHS]
      have hrn : r ≤ cert.n := by omega
      have hdvd : choose cert.n r ∣ L := choose_dvd_prodChooseUp cert.n cert.n r hrn
      have hmulL : ((L / choose cert.n r : Nat) : Int) * (choose cert.n r : Int) = (L : Int) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hinner :
          sumRange cert.d (fun j =>
            if j = 0 then 0 else sigAt cert.sig j * signPow j *
              ((choose r j : Int) * ((2 ^ (cert.d - r) : Nat) : Int) * levelA cert.n c r)) =
          ((2 ^ (cert.d - r) : Nat) : Int) * levelA cert.n c r *
            sumRange cert.d (fun j => if j = 0 then 0 else sigAt cert.sig j * signPow j * (choose r j : Int)) := by
        rw [← sumRange_mul_left]
        apply sumRange_congr; intro j _
        split
        · simp
        · grind
      rw [hinner]
      grind
    rw [hsplit]; congr 1
    have hS0 : levelS cert.n cert.d c 0 =
        sumRange cert.d (fun r => ((2 ^ (cert.d - r) : Nat) : Int) * levelA cert.n c r) := by
      rw [fourier_level_sum_eq cert.n cert.d 0 c]
      simp only [signPow, Nat.zero_mod, ↓reduceIte, Int.one_mul]
      apply sumRange_congr; intro r _
      simp [choose_zero_right]
    have hSj : sumRange cert.d (fun r =>
          sumRange cert.d (fun j =>
            if j = 0 then 0 else sigAt cert.sig j * signPow j *
              ((choose r j : Int) * ((2 ^ (cert.d - r) : Nat) : Int) * levelA cert.n c r))) =
        sumRange cert.d (fun j => if j = 0 then 0 else sigAt cert.sig j * levelS cert.n cert.d c j) := by
      rw [sumRange_swap_sumRange]
      apply sumRange_congr; intro j _
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]
        clear hsplit hS0 hsum_eq hlhs_eq hlhs_lb hbool h0 h1
        induction cert.d with
        | zero => rfl
        | succ k ih => simp [sumRange, ih]
      · simp only [hj, ↓reduceIte]
        rw [fourier_level_sum_eq cert.n cert.d j c, ← Int.mul_assoc, ← sumRange_mul_left]
    rw [hS0, hSj]
  -- Step D: Upper-bound RHS by `granular_parseval_tangent_cube` and derive contradiction!
  have hgp := granular_parseval_tangent_cube cert.n cert.d hdn c hbool cert.p0 cert.q0 cert.denSig
    hq0 hdenSig (sigAt cert.sig) hsig
  have hrhs_ub :
      cert.denW * (L : Int) *
        (cert.denSig * (2 * cert.p0 * cert.q0 - cert.q0 * cert.q0) * ((2 ^ cert.d : Nat) : Int) * levelS cert.n cert.d c 0 +
          cert.q0 * cert.q0 * sumRange cert.d (fun j => if j = 0 then 0 else sigAt cert.sig j * levelS cert.n cert.d c j)) ≤
      cert.denW * (L : Int) *
        (cert.denSig * (cert.p0 * cert.p0) * (((2 ^ cert.d : Nat) : Int) * ((2 ^ cert.d : Nat) : Int))) :=
    Int.mul_le_mul_of_nonneg_left hgp (Int.mul_nonneg (by omega) (by omega))
  have hcombined :
      (cert.denSig * (L : Int) * (((2 ^ cert.d : Nat) : Int) * ((2 ^ cert.d : Nat) : Int))) *
        (cert.q0 * cert.q0 * farkasLB cert.weights) ≤
      (cert.denSig * (L : Int) * (((2 ^ cert.d : Nat) : Int) * ((2 ^ cert.d : Nat) : Int))) *
        (cert.denW * (cert.p0 * cert.p0)) := by
    have hle : cert.q0 * cert.q0 * cert.denSig * (((2 ^ cert.d : Nat) : Int) * ((2 ^ cert.d : Nat) : Int)) *
        ((L : Int) * farkasLB cert.weights) ≤
        cert.denW * (L : Int) *
        (cert.denSig * (cert.p0 * cert.p0) * (((2 ^ cert.d : Nat) : Int) * ((2 ^ cert.d : Nat) : Int))) := by
      rw [← hlhs_eq, hsum_eq, hrhs_eq] at hlhs_lb
      omega
    grind
  have hpos_scale : (0 : Int) < cert.denSig * (L : Int) * (((2 ^ cert.d : Nat) : Int) * ((2 ^ cert.d : Nat) : Int)) := by
    have h2 : (0 : Int) < ((2 ^ cert.d : Nat) : Int) := by
      have := Nat.two_pow_pos cert.d; omega
    exact Int.mul_pos (Int.mul_pos hdenSig (by omega)) (Int.mul_pos h2 h2)
  have hstrict :
      (cert.denSig * (L : Int) * (((2 ^ cert.d : Nat) : Int) * ((2 ^ cert.d : Nat) : Int))) *
        (cert.denW * (cert.p0 * cert.p0)) <
      (cert.denSig * (L : Int) * (((2 ^ cert.d : Nat) : Int) * ((2 ^ cert.d : Nat) : Int))) *
        (cert.q0 * cert.q0 * farkasLB cert.weights) :=
    Int.mul_lt_mul_of_pos_left hfarkas hpos_scale
  omega


/-! ### Section 5: Fast Kernel Binomial Evaluator, 21 Exact World-Record Certificates (`d = 4..24`), and Sharpness Witnesses -/

/-- Truncated Pascal row `[C(n, 0), C(n, 1), ..., C(n, maxK)]` computed in `O(n * maxK)` additions. -/
def nextPascalRow (prev : List Nat) (maxK : Nat) : List Nat :=
  let rec go (idx : Nat) (rem : List Nat) : List Nat :=
    match idx with
    | 0 => []
    | idx' + 1 =>
      match rem with
      | a :: b :: rest => (a + b) :: go idx' (b :: rest)
      | [a] => [a]
      | [] => []
  1 :: go maxK prev

def pascalRow (n maxK : Nat) : List Nat :=
  match n with
  | 0 => 1 :: List.replicate maxK 0
  | n' + 1 => nextPascalRow (pascalRow n' maxK) maxK

theorem nextPascalRow_go_getD (idx : Nat) (rem : List Nat) (j : Nat) (hj : j < idx) :
    (nextPascalRow.go idx rem).getD j 0 =
    if j + 1 < rem.length then rem.getD j 0 + rem.getD (j + 1) 0
    else if j < rem.length then rem.getD j 0 else 0 := by
  induction idx generalizing rem j with
  | zero => omega
  | succ idx' ih =>
    cases rem with
    | nil => simp [nextPascalRow.go]
    | cons a rest =>
      cases rest with
      | nil =>
        cases j with
        | zero => simp [nextPascalRow.go]
        | succ j' => simp [nextPascalRow.go]
      | cons b rest' =>
        cases j with
        | zero => simp [nextPascalRow.go]
        | succ j' =>
          simp only [nextPascalRow.go, List.getD_cons_succ, List.length_cons]
          have h := ih (b :: rest') j' (by omega)
          rw [h]
          simp only [List.length_cons]
          by_cases h1 : j' + 1 < rest'.length + 1
          · have h2 : j' + 1 + 1 < rest'.length + 1 + 1 := by omega
            simp only [h1, h2, ↓reduceIte, List.getD_cons_succ]
          · have h2 : ¬ (j' + 1 + 1 < rest'.length + 1 + 1) := by omega
            by_cases h3 : j' < rest'.length + 1
            · have h4 : j' + 1 < rest'.length + 1 + 1 := by omega
              simp only [h1, h2, h3, h4, ↓reduceIte]
            · have h4 : ¬ (j' + 1 < rest'.length + 1 + 1) := by omega
              simp only [h1, h2, h3, h4, ↓reduceIte]

theorem pascalRow_length (n maxK : Nat) : (pascalRow n maxK).length = maxK + 1 := by
  induction n with
  | zero => simp [pascalRow]
  | succ n' ih =>
    simp only [pascalRow, nextPascalRow, List.length_cons]
    suffices ∀ (idx : Nat) (rem : List Nat), idx < rem.length → (nextPascalRow.go idx rem).length = idx by
      have := this maxK (pascalRow n' maxK) (by omega)
      omega
    intro idx
    induction idx with
    | zero => intro rem _; rfl
    | succ idx' ihi =>
      intro rem hlen
      cases rem with
      | nil => simp at hlen
      | cons a rest =>
        cases rest with
        | nil => simp at hlen
        | cons b rest' =>
          simp only [nextPascalRow.go, List.length_cons]
          have := ihi (b :: rest') (by simp at hlen ⊢; omega)
          omega

theorem pascalRow_getD_eq_choose (n maxK k : Nat) (hk : k ≤ maxK) :
    (pascalRow n maxK).getD k 0 = choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [pascalRow, List.getD_cons_succ, choose]
      simp [List.getD]
      by_cases hlt : k' < maxK
      · simp [hlt]
      · omega
  | succ n' ih =>
    cases k with
    | zero => simp [pascalRow, nextPascalRow, choose_zero_right]
    | succ k' =>
      simp only [pascalRow, nextPascalRow, List.getD_cons_succ, choose]
      rw [nextPascalRow_go_getD maxK (pascalRow n' maxK) k' (by omega)]
      have hlen := pascalRow_length n' maxK
      have hlt : k' + 1 < (pascalRow n' maxK).length := by omega
      simp only [hlt, ↓reduceIte]
      rw [ih k' (by omega), ih (k' + 1) (by omega)]

/-- Fast `O(n * d)` binomial table evaluator, proved equal to `choose n r` for all `r ≤ d`. -/
def chooseFast (n k : Nat) : Nat := (pascalRow n k).getD k 0

theorem chooseFast_eq_choose (n k : Nat) : chooseFast n k = choose n k :=
  pascalRow_getD_eq_choose n k k (Nat.le_refl k)

def momentLHSFast (cert : DualCert) (r : Nat) : Int :=
  cert.q0 * cert.q0 * cert.denSig * ((2 ^ (cert.d + r) : Nat) : Int) *
    sumOver cert.weights (fun p => p.2 * ((pascalRow p.1 cert.d).getD r 0 : Int))

def momentRHSFast (cert : DualCert) (r : Nat) : Int :=
  cert.denW * ((pascalRow cert.n cert.d).getD r 0 : Int) *
    (cert.denSig * (2 * cert.p0 * cert.q0 - cert.q0 * cert.q0) * ((2 ^ cert.d : Nat) : Int) +
      cert.q0 * cert.q0 * sumRange cert.d (fun j =>
        if j = 0 then 0 else sigAt cert.sig j * signPow j * ((pascalRow r cert.d).getD j 0 : Int)))

theorem momentLHSFast_eq (cert : DualCert) (r : Nat) (hr : r ≤ cert.d) :
    momentLHSFast cert r = momentLHS cert r := by
  simp only [momentLHSFast, momentLHS]
  congr 1
  apply sumOver_congr; intro p _
  rw [pascalRow_getD_eq_choose p.1 cert.d r hr]

theorem momentRHSFast_eq (cert : DualCert) (r : Nat) (hr : r ≤ cert.d) :
    momentRHSFast cert r = momentRHS cert r := by
  simp only [momentRHSFast, momentRHS]
  rw [pascalRow_getD_eq_choose cert.n cert.d r hr]
  congr 2
  congr 1
  apply sumRange_congr; intro j hj
  by_cases hj0 : j = 0
  · simp [hj0]
  · simp only [hj0, ↓reduceIte]
    rw [pascalRow_getD_eq_choose r cert.d j hj]

def checkCertFast (cert : DualCert) : Bool :=
  decide (cert.d ≤ cert.n) &&
  decide (0 < cert.q0) &&
  decide (0 < cert.denSig) &&
  decide (0 < cert.denW) &&
  cert.weights.all (fun p => decide (p.1 ≤ cert.n)) &&
  allRange cert.d (fun j =>
    if j = 0 then true else decide (-cert.denSig ≤ sigAt cert.sig j ∧ sigAt cert.sig j ≤ cert.denSig)) &&
  allRange cert.d (fun r => decide (momentLHSFast cert r = momentRHSFast cert r)) &&
  decide (cert.denW * (cert.p0 * cert.p0) < cert.q0 * cert.q0 * farkasLB cert.weights)

theorem checkCert_of_fast (cert : DualCert) (h : checkCertFast cert = true) :
    checkCert cert = true := by
  simp only [checkCertFast, checkCert, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  refine ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ?_⟩, h8⟩
  rw [allRange_true_iff] at h7 ⊢
  intro r hr
  have hr7 := h7 r hr
  simp only [decide_eq_true_eq] at hr7 ⊢
  rw [← momentLHSFast_eq cert r hr, ← momentRHSFast_eq cert r hr]
  exact hr7

/-- Shortcut theorem: any certificate passing `checkCertFast cert = true` by `decide`
    immediately refutes degree-≤ `d` fully sensitive Boolean functions on `{0, 1}^n`. -/
theorem refute_of_fast_cert (cert : DualCert) (h : checkCertFast cert = true)
    (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits cert.n, evalPoly cert.n cert.d c x = 0 ∨ evalPoly cert.n cert.d c x = 1)
    (h0 : ∀ x ∈ allBits cert.n, popcount x = 0 → evalPoly cert.n cert.d c x = 0)
    (h1 : ∀ x ∈ allBits cert.n, popcount x = 1 → evalPoly cert.n cert.d c x = 1) :
    False :=
  lagrange_farkas_contradiction cert (checkCert_of_fast cert h) c hbool h0 h1

def cert_d4 : DualCert :=
  { n := 10, d := 4, p0 := 5, q0 := 16, denSig := 1,
    sig := [1, 1, 1, -1],
    denW := 512,
    weights := [(0, -269), (1, 880), (2, -735), (8, -75), (10, 7)] }

/-- Exact kernel-verified bound: no degree-≤ `4` Boolean function on `{0,1}^10` is fully sensitive at `0` (`bs(f) ≤ 9`). -/
theorem bs_deg4_le_9 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 10, evalPoly 10 4 c x = 0 ∨ evalPoly 10 4 c x = 1)
    (h0 : ∀ x ∈ allBits 10, popcount x = 0 → evalPoly 10 4 c x = 0)
    (h1 : ∀ x ∈ allBits 10, popcount x = 1 → evalPoly 10 4 c x = 1) : False :=
  refute_of_fast_cert cert_d4 (by decide) c hbool h0 h1

def cert_d5 : DualCert :=
  { n := 15, d := 5, p0 := 1, q0 := 2, denSig := 1,
    sig := [-1, 1, 1, -1, -1],
    denW := 450560,
    weights := [(0, -174592), (1, 483450), (2, -336000), (5, 3003), (13, 41475), (15, -17336)] }

/-- Exact kernel-verified bound: no degree-≤ `5` Boolean function on `{0,1}^15` is fully sensitive at `0` (`bs(f) ≤ 14`). -/
theorem bs_deg5_le_14 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 15, evalPoly 15 5 c x = 0 ∨ evalPoly 15 5 c x = 1)
    (h0 : ∀ x ∈ allBits 15, popcount x = 0 → evalPoly 15 5 c x = 0)
    (h1 : ∀ x ∈ allBits 15, popcount x = 1 → evalPoly 15 5 c x = 1) : False :=
  refute_of_fast_cert cert_d5 (by decide) c hbool h0 h1

def cert_d6 : DualCert :=
  { n := 21, d := 6, p0 := 1, q0 := 2, denSig := 1,
    sig := [-1, -1, 1, 1, 1, -1],
    denW := 133120,
    weights := [(0, -68497), (1, 211107), (2, -168000), (6, 25194), (15, 1938), (20, -3081), (21, 1339)] }

/-- Exact kernel-verified bound: no degree-≤ `6` Boolean function on `{0,1}^21` is fully sensitive at `0` (`bs(f) ≤ 20`). -/
theorem bs_deg6_le_20 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 21, evalPoly 21 6 c x = 0 ∨ evalPoly 21 6 c x = 1)
    (h0 : ∀ x ∈ allBits 21, popcount x = 0 → evalPoly 21 6 c x = 0)
    (h1 : ∀ x ∈ allBits 21, popcount x = 1 → evalPoly 21 6 c x = 1) : False :=
  refute_of_fast_cert cert_d6 (by decide) c hbool h0 h1

def cert_d7 : DualCert :=
  { n := 27, d := 7, p0 := 1, q0 := 2, denSig := 1000,
    sig := [1000, -1000, -1000, 1000, 1000, -309, -1000],
    denW := 862912512000,
    weights := [(0, -482875479328), (1, 1461953617047), (2, -1157716031472), (3, -110223750), (6, 205250492304), (21, -57333959826), (25, 48571890003), (27, -17740304978)] }

/-- Exact kernel-verified bound: no degree-≤ `7` Boolean function on `{0,1}^27` is fully sensitive at `0` (`bs(f) ≤ 26`). -/
theorem bs_deg7_le_26 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 27, evalPoly 27 7 c x = 0 ∨ evalPoly 27 7 c x = 1)
    (h0 : ∀ x ∈ allBits 27, popcount x = 0 → evalPoly 27 7 c x = 0)
    (h1 : ∀ x ∈ allBits 27, popcount x = 1 → evalPoly 27 7 c x = 1) : False :=
  refute_of_fast_cert cert_d7 (by decide) c hbool h0 h1

def cert_d8 : DualCert :=
  { n := 34, d := 8, p0 := 17, q0 := 32, denSig := 1000000,
    sig := [1000000, 84746, -1000000, -1000000, 1000000, 1000000, 202471, -1000000],
    denW := 23855104000000,
    weights := [(0, -12539061405741), (1, 38542269875200), (2, -31041796224978), (3, -836419584), (4, 368063124), (6, 6096015794800), (28, 924804712604), (32, -760773151875), (34, 269952756450)] }

/-- Exact kernel-verified bound: no degree-≤ `8` Boolean function on `{0,1}^34` is fully sensitive at `0` (`bs(f) ≤ 33`). -/
theorem bs_deg8_le_33 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 34, evalPoly 34 8 c x = 0 ∨ evalPoly 34 8 c x = 1)
    (h0 : ∀ x ∈ allBits 34, popcount x = 0 → evalPoly 34 8 c x = 0)
    (h1 : ∀ x ∈ allBits 34, popcount x = 1 → evalPoly 34 8 c x = 1) : False :=
  refute_of_fast_cert cert_d8 (by decide) c hbool h0 h1

def cert_d9 : DualCert :=
  { n := 43, d := 9, p0 := 1, q0 := 2, denSig := 500,
    sig := [500, 500, 500, -500, -500, 500, 500, 207, -500],
    denW := 2168675560325120000,
    weights := [(0, -1660187846461636800), (1, 5146964165168348831), (2, -4194871623947855280), (3, -855829000249916), (6, 921837829760640936), (13, -249786717649839127), (30, 92169561698470600), (37, -107552113672677245), (41, 81664920857519733), (43, -29382346752721732)] }

/-- Exact kernel-verified bound: no degree-≤ `9` Boolean function on `{0,1}^43` is fully sensitive at `0` (`bs(f) ≤ 42`). -/
theorem bs_deg9_le_42 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 43, evalPoly 43 9 c x = 0 ∨ evalPoly 43 9 c x = 1)
    (h0 : ∀ x ∈ allBits 43, popcount x = 0 → evalPoly 43 9 c x = 0)
    (h1 : ∀ x ∈ allBits 43, popcount x = 1 → evalPoly 43 9 c x = 1) : False :=
  refute_of_fast_cert cert_d9 (by decide) c hbool h0 h1

def cert_d10 : DualCert :=
  { n := 52, d := 10, p0 := 15, q0 := 32, denSig := 500,
    sig := [-500, 101, 500, 500, -500, -500, 500, 500, 106, -500],
    denW := 36460136949350400000,
    weights := [(0, -31090294876674887700), (1, 96681392394207770864), (2, -78922645943454038700), (3, -465209949581913250), (4, 236150526864448625), (6, 17950856205381769670), (13, -5843348056584458000), (39, -1670083649080583000), (46, 1488442271280833830), (51, -1705164742608970214), (52, 1061147260915627875)] }

/-- Exact kernel-verified bound: no degree-≤ `10` Boolean function on `{0,1}^52` is fully sensitive at `0` (`bs(f) ≤ 51`). -/
theorem bs_deg10_le_51 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 52, evalPoly 52 10 c x = 0 ∨ evalPoly 52 10 c x = 1)
    (h0 : ∀ x ∈ allBits 52, popcount x = 0 → evalPoly 52 10 c x = 0)
    (h1 : ∀ x ∈ allBits 52, popcount x = 1 → evalPoly 52 10 c x = 1) : False :=
  refute_of_fast_cert cert_d10 (by decide) c hbool h0 h1

def cert_d11 : DualCert :=
  { n := 63, d := 11, p0 := 1, q0 := 2, denSig := 250,
    sig := [-250, -250, 250, 250, 250, -250, -250, 227, 250, 250, -250],
    denW := 1250122169380158570496000000,
    weights := [(0, -1249829425670968682739177440), (1, 3905322605686107457339954950), (2, -3209492464074245018414745000), (3, -4206215912622585583762040), (6, 745257687361311784271757600), (13, -259153853936777360570259789), (23, 91646459856478671607603140), (40, -41373454849834931601808800), (50, 45447487799673467164191240), (57, -46058495683343051217058750), (61, 35353395982657943828144325), (63, -12913726558437694084839436)] }

/-- Exact kernel-verified bound: no degree-≤ `11` Boolean function on `{0,1}^63` is fully sensitive at `0` (`bs(f) ≤ 62`). -/
theorem bs_deg11_le_62 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 63, evalPoly 63 11 c x = 0 ∨ evalPoly 63 11 c x = 1)
    (h0 : ∀ x ∈ allBits 63, popcount x = 0 → evalPoly 63 11 c x = 0)
    (h1 : ∀ x ∈ allBits 63, popcount x = 1 → evalPoly 63 11 c x = 1) : False :=
  refute_of_fast_cert cert_d11 (by decide) c hbool h0 h1

def cert_d12 : DualCert :=
  { n := 74, d := 12, p0 := 17, q0 := 32, denSig := 1000000,
    sig := [-1000000, -1000000, 1000000, 856603, 379536, 1000000, -1000000, -1000000, 1000000, 1000000, -1000000, -1000000],
    denW := 939403823876601995591680000000,
    weights := [(0, -998992152796486434622121201732), (1, 3105373174647796819430749296640), (2, -2541160721646565065982479812540), (3, -1297653261990381220700160), (4, -1242282363111293931211785), (6, 576763219850751140327247414560), (13, -195561347224726183527848931840), (24, 86027684198891604790630787638), (50, 48369179703205364026744581572), (61, -47507495712570338245115266560), (68, 51748539895110376541578107865), (72, -42490480281920969636473778370), (74, 16145678294426413296720714712)] }

/-- Exact kernel-verified bound: no degree-≤ `12` Boolean function on `{0,1}^74` is fully sensitive at `0` (`bs(f) ≤ 73`). -/
theorem bs_deg12_le_73 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 74, evalPoly 74 12 c x = 0 ∨ evalPoly 74 12 c x = 1)
    (h0 : ∀ x ∈ allBits 74, popcount x = 0 → evalPoly 74 12 c x = 0)
    (h1 : ∀ x ∈ allBits 74, popcount x = 1 → evalPoly 74 12 c x = 1) : False :=
  refute_of_fast_cert cert_d12 (by decide) c hbool h0 h1

def cert_d13 : DualCert :=
  { n := 87, d := 13, p0 := 1, q0 := 2, denSig := 250,
    sig := [250, -250, -250, 250, 250, 121, 250, -250, -250, 250, 250, -250, -250],
    denW := 47652178288348142603569592480563200000,
    weights := [(0, -63598599157735326400859497791863050240), (1, 198402679701398822883233190047874791775), (2, -162737452767745587060375827715838735104), (3, -448421482790511618572643263573340000), (6, 38058697393565833607677080180311597440), (13, -14099775702165703367038696074434436000), (22, 6013048066259617246462086309330284160), (35, -2305437469539580360070287050569551776), (52, 1638889426110859571650881509629046784), (65, -2255971359902409635738029950591149115), (74, 2694396610180536843590347852845024000), (81, -2754838764634244307664888502913994340), (85, 2243625962163726864651617703914156256), (87, -850840455166034266945333254120643840)] }

/-- Exact kernel-verified bound: no degree-≤ `13` Boolean function on `{0,1}^87` is fully sensitive at `0` (`bs(f) ≤ 86`). -/
theorem bs_deg13_le_86 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 87, evalPoly 87 13 c x = 0 ∨ evalPoly 87 13 c x = 1)
    (h0 : ∀ x ∈ allBits 87, popcount x = 0 → evalPoly 87 13 c x = 0)
    (h1 : ∀ x ∈ allBits 87, popcount x = 1 → evalPoly 87 13 c x = 1) : False :=
  refute_of_fast_cert cert_d13 (by decide) c hbool h0 h1

def cert_d14 : DualCert :=
  { n := 100, d := 14, p0 := 15, q0 := 32, denSig := 1000,
    sig := [1000, 1000, -1000, -1000, 1000, 1000, 497, 1000, -1000, -1000, 1000, 1000, -1000, -1000],
    denW := 13012228155868115562343421706240000,
    weights := [(0, -17517628662367173840201640505983350), (1, 54730627332240741701131970770476000), (2, -45018137625629650811732173273202700), (3, -7065407493483728515579254574080), (6, 10469677396082395042939036281632000), (13, -3810510431752872407228597765439526), (23, 1728138478554719019375269696925093), (36, -1005162778499057857397126113205500), (63, -584549518687936110104971691059544), (64, -52140046491212714296854022142250), (77, 538949698626683893414376077978950), (87, -596595460486483061050071949218125), (94, 634864777174151772693178637596000), (98, -522670104356732073701117443210068), (100, 198938093344153952027836696787100)] }

/-- Exact kernel-verified bound: no degree-≤ `14` Boolean function on `{0,1}^100` is fully sensitive at `0` (`bs(f) ≤ 99`). -/
theorem bs_deg14_le_99 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 100, evalPoly 100 14 c x = 0 ∨ evalPoly 100 14 c x = 1)
    (h0 : ∀ x ∈ allBits 100, popcount x = 0 → evalPoly 100 14 c x = 0)
    (h1 : ∀ x ∈ allBits 100, popcount x = 1 → evalPoly 100 14 c x = 1) : False :=
  refute_of_fast_cert cert_d14 (by decide) c hbool h0 h1

def cert_d15 : DualCert :=
  { n := 115, d := 15, p0 := 1, q0 := 2, denSig := 250,
    sig := [-250, 250, 250, -250, -250, 250, 250, 167, 250, -250, -250, 250, 250, -250, -250],
    denW := 11491035440004765628497602999753312783805972480000,
    weights := [(0, -18696387385815991705891289808214143874141049256960), (1, 58504405488572511261810910454593962239048281643100), (2, -48052988859859950146163258497364631635322134863520), (3, -283014112123301574031734940473724773519485731920), (6, 11508159826341045783379172854555678762295627826000), (13, -4423358544181737656178348054592304241423150001134), (22, 2036698291643614136312884390113187218536636964000), (35, -918736421861889386344453234840499879540447636880), (49, 507586142427656878867152228964697862392652506475), (66, -392717493094963535931369422017020783294902645600), (80, 437329678418951594383727003963060954233114106880), (93, -524715822676333462359655054671214792586526331420), (102, 594435987887312566527524392507742881975665365520), (109, -599382059926010585699147505765201345670010767350), (113, 487455034901438028219009852104358267831440289849), (115, -184769750652352196901124658863946860815711467040)] }

/-- Exact kernel-verified bound: no degree-≤ `15` Boolean function on `{0,1}^115` is fully sensitive at `0` (`bs(f) ≤ 114`). -/
theorem bs_deg15_le_114 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 115, evalPoly 115 15 c x = 0 ∨ evalPoly 115 15 c x = 1)
    (h0 : ∀ x ∈ allBits 115, popcount x = 0 → evalPoly 115 15 c x = 0)
    (h1 : ∀ x ∈ allBits 115, popcount x = 1 → evalPoly 115 15 c x = 1) : False :=
  refute_of_fast_cert cert_d15 (by decide) c hbool h0 h1

def cert_d16 : DualCert :=
  { n := 130, d := 16, p0 := 17, q0 := 32, denSig := 500,
    sig := [500, -500, 500, 500, -500, -500, 500, 500, 369, 500, -500, -500, 500, 500, -500, -500],
    denW := 2652634651496238668841392471651242263366466535424000,
    weights := [(0, -4317926054135358303281131402086376523509288026755520), (1, 13546666920167926311183123012488355724868982586521600), (2, -11218658778595075878379861214493441588299018873280000), (3, 50827107200720387710116851548279279538583075965757), (6, 2612264042743294669348630809730497915075960858624000), (13, -977077830159628024940479854127664331356005927603200), (23, 471524370818331399593017583308468140007685707438800), (35, -252668473610419691330019095536655689077009559765035), (51, 174215660993550744318662717659747643843508330078150), (79, 108829120494279366127924132075043384698044269103000), (80, 15967771049705891444442883814908743035191477453312), (95, -103799430740189290048651657241530098046266701791080), (107, 111174444888311290716379764100458292570105216361000), (117, -114459603759856005620453349175858726937247302016000), (124, 119895702850967787883547670041364867842181952512000), (128, -98392852082338235907213585701332623316480237703232), (130, 37407547594292497984551763073938230521477313320448)] }

/-- Exact kernel-verified bound: no degree-≤ `16` Boolean function on `{0,1}^130` is fully sensitive at `0` (`bs(f) ≤ 129`). -/
theorem bs_deg16_le_129 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 130, evalPoly 130 16 c x = 0 ∨ evalPoly 130 16 c x = 1)
    (h0 : ∀ x ∈ allBits 130, popcount x = 0 → evalPoly 130 16 c x = 0)
    (h1 : ∀ x ∈ allBits 130, popcount x = 1 → evalPoly 130 16 c x = 1) : False :=
  refute_of_fast_cert cert_d16 (by decide) c hbool h0 h1

def cert_d17 : DualCert :=
  { n := 146, d := 17, p0 := 1, q0 := 2, denSig := 1000000,
    sig := [1000000, -1000000, -1000000, 1000000, 1000000, -1000000, -1000000, 1000000, 1000000, 790227, 1000000, -1000000, -1000000, 1000000, 1000000, -1000000, -1000000],
    denW := 22031491324722906386841481068711035873941460278717806972764160000000,
    weights := [(0, -40429317276904571229078514808512727462959288788217065795367448355840), (1, 127216505335418833892062974177844114691523190605053603628103616499225), (2, -105426755931158819147905591210037234222088433471897547069040781324800), (3, -662992506021787286802853337265250772973207248486749317011865600), (6, 25343778491741094252006996172563444316000720510503978466102364854272), (13, -10122314604078662628298507629247526601437991144712051393387629849600), (22, 5023152926406651539298766718568241074993415276834370681112073185280), (34, -2375144535552475215912807863263040032310704342440832736784600537600), (49, 1221884890035424568620875552695814678983764218487190316605404387340), (65, -786624097394676733760062945725379235311509126187559427822671534427), (81, 656310062761238984532323542894811674344799367906886405332686607868), (97, -673641821264404664719644851937716595804386669095483822937284229830), (112, 791958903173406172155720086544295286530055067513176657690807385600), (124, -963119027973597154248358439368780611292252252340979947249743370240), (133, 1030539079885647737866329139361691040394450298198868654235395507200), (140, -1017139014705507802703708067432880182664433234999660401836585412608), (144, 820457217779029574631900358200430050617774475206698526516165568000), (146, -309867605662590357261887079810292618746197582565105991954757514240)] }

/-- Exact kernel-verified bound: no degree-≤ `17` Boolean function on `{0,1}^146` is fully sensitive at `0` (`bs(f) ≤ 145`). -/
theorem bs_deg17_le_145 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 146, evalPoly 146 17 c x = 0 ∨ evalPoly 146 17 c x = 1)
    (h0 : ∀ x ∈ allBits 146, popcount x = 0 → evalPoly 146 17 c x = 0)
    (h1 : ∀ x ∈ allBits 146, popcount x = 1 → evalPoly 146 17 c x = 1) : False :=
  refute_of_fast_cert cert_d17 (by decide) c hbool h0 h1

def cert_d18 : DualCert :=
  { n := 163, d := 18, p0 := 1, q0 := 2, denSig := 1000000,
    sig := [1000000, 1000000, -1000000, -1000000, 1000000, 1000000, -1000000, -1000000, 1000000, 1000000, 266044, 347481, -1000000, -1000000, 1000000, 1000000, -1000000, -1000000],
    denW := 262679230976526871414616454973163564442262015643689254754713600000000,
    weights := [(0, -300291817869645589385811723651242157785594354691675729892388455588800), (1, 939133170531490305705589704323842883337815648657136939525440781712050), (2, -773651480530986885885294323847077666512339591649329653216728743128000), (3, 1071468339565749829891886793154946271299095514478370163049411677376), (4, -538720206781659009145025404131909371740627254433465885947123840000), (6, 179950294872153214094191816432522770415845914767026026518025775014400), (13, -65542549922698587735322671416306934624434953106582379536423293564800), (23, 30074175359683109886180708717308075859298049456360637918856599859200), (35, -14668063892372392688578995440310689852880626413497930600478612998000), (49, 5553822803641395219704353874462621920989058081299886804127655569000), (66, -954980554960990056203824399572800067409711510566901756345637064000), (97, -1187802859721049966730715897315272877580339223409531538983139385875), (114, 3179018089865505587566046090844028690933952485004075674440847776000), (128, -4891602504677829276728016991387219635948042330031357444855594253376), (140, 5716156764397236884066752221605910759090706925673293421625695360000), (150, -6206377409976084136882578018166930819120065507773786372141273203200), (157, 6698231444399784212991067757161001300087284544506624600949302192000), (161, -5576732632739747809132058543163307980526362452789745523909603405575), (163, 2133790179364514529647597397772650972214963708604627141685407271600)] }

/-- Exact kernel-verified bound: no degree-≤ `18` Boolean function on `{0,1}^163` is fully sensitive at `0` (`bs(f) ≤ 162`). -/
theorem bs_deg18_le_162 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 163, evalPoly 163 18 c x = 0 ∨ evalPoly 163 18 c x = 1)
    (h0 : ∀ x ∈ allBits 163, popcount x = 0 → evalPoly 163 18 c x = 0)
    (h1 : ∀ x ∈ allBits 163, popcount x = 1 → evalPoly 163 18 c x = 1) : False :=
  refute_of_fast_cert cert_d18 (by decide) c hbool h0 h1

def cert_d19 : DualCert :=
  { n := 181, d := 19, p0 := 1, q0 := 2, denSig := 256,
    sig := [-256, -256, 256, 256, -256, 256, 256, -209, -256, 256, 256, 113, 147, -256, -256, 256, 256, -256, -256],
    denW := 32334026419378637434813070672178274114002805049298804563706096895320391680000,
    weights := [(0, -41581890451564648212022028773460955887788199768664938319961661030013222912000), (1, 130312288463001118628489752074419294681675624850983129779672620651512812032000), (2, -107515372060333521207745697520434731525178777492693254225553521967183179200000), (6, 25277241403698881911902023790216128162345073114620897071042716609380564598784), (13, -9400781164053851569644335864761530264367527860745978104449030078962611200000), (23, 4487911182928157138850434580843356596370858922848078643521602675536201600000), (35, -2354384343774969138956929069912077545990034700631268226344991478161962851250), (49, 1032754568507217878631216298286590226140186743707689108662122232245952000000), (66, -29571141606895020559251240062093525231998220986647512721888488912729664000), (67, -270809849459278845844550745400293954268726902928937050462936239599884078125), (114, 70582985429991247107611180826984385401177798535589538144968347063920000000), (115, 135053380035007139252794686706473691806982207416003707953100012794330578750), (131, -246864687383182165229709426523879818027030196631850594460412479209357449769), (132, -184615627640865854562857438608633428873289499195697437612874365251584000000), (146, 610886513571634410544032184751015866621447373349191190989658732667354752000), (158, -702308284421699080866573215307202236506790524958195887493287789803929600000), (168, 753554696486900123776105038616653550265676057542618229485870112590643200000), (175, -808197033592580724524943273562888383819173405601220420593919483376071808000), (179, 670827433434398453997514741565501449508476009512959433777311804761898306250), (181, -256305983261815112594608008197712040083954505478168923595447778079144304640)] }

/-- Exact kernel-verified bound: no degree-≤ `19` Boolean function on `{0,1}^181` is fully sensitive at `0` (`bs(f) ≤ 180`). -/
theorem bs_deg19_le_180 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 181, evalPoly 181 19 c x = 0 ∨ evalPoly 181 19 c x = 1)
    (h0 : ∀ x ∈ allBits 181, popcount x = 0 → evalPoly 181 19 c x = 0)
    (h1 : ∀ x ∈ allBits 181, popcount x = 1 → evalPoly 181 19 c x = 1) : False :=
  refute_of_fast_cert cert_d19 (by decide) c hbool h0 h1

def cert_d20 : DualCert :=
  { n := 199, d := 20, p0 := 1, q0 := 2, denSig := 128,
    sig := [128, 128, -128, 128, 128, -128, -47, 128, -128, -128, 128, 128, 77, 100, -128, -128, 128, 128, -128, -128],
    denW := 1268652487225469779748015909341603488107889828527550887863443078304827116177326080000,
    weights := [(0, -1729616602381308371241620629671018346671390435186733705111937351722684418553629928000), (1, 5431658551503213301767045541388565834207297210452136391644834883021541889287505101760), (2, -4490881199287597708844585829068434705393796577400619227649340249680556530476942920000), (6, 1065087263502189714401952069986308306989090516901059423595138106197884554450490281472), (13, -402813876131753281281542393298240553977850864278646397967869696853191330391433680000), (23, 197726523462414659924779409954426514397404296261454392939426010327333926532174240000), (35, -107281833886668614444862841442073067221471527021119549523991774895862077786723578750), (50, 53808438508674236258639658124907837283170522682234934054604759668311440430804248000), (67, -23663854519087971080209464961627382252261616471164975942056834414338849548132919375), (90, 5678246467358106912742727815642024082811538100330724364321115208592262065555200000), (91, 2047749047649261201522566841688811751768089851985975316493021321009493101164866400), (108, 500822682943008278811735858156119917801346652040908038794190168187871260823080000), (131, -4531382753811811709040662541675944924078449809188086293454493523643202520341580947), (132, -4059977684252741590448220338147923397779487706557422563485412522983799527934030000), (149, 16135079052509579709943588601404034020118315680673494607400758276565323878471896000), (164, -22417309983220043522616650103648139761313429014673832997233435821443798413863290000), (176, 25815138687558800872586880601121909216103862465331869109351467902347958810908255040), (186, -27544182870503620100414166151619075330306565785096612084913465564198655254214185600), (193, 29408388925592271342121773225361880459012135778745524376355459884474270119523560000), (197, -24344916483281472147132901971165799331458404583874954248191569614307637225637320000), (199, 9288934141382695292327807150067665937129522431681126335754512636961309761432704000)] }

/-- Exact kernel-verified bound: no degree-≤ `20` Boolean function on `{0,1}^199` is fully sensitive at `0` (`bs(f) ≤ 198`). -/
theorem bs_deg20_le_198 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 199, evalPoly 199 20 c x = 0 ∨ evalPoly 199 20 c x = 1)
    (h0 : ∀ x ∈ allBits 199, popcount x = 0 → evalPoly 199 20 c x = 0)
    (h1 : ∀ x ∈ allBits 199, popcount x = 1 → evalPoly 199 20 c x = 1) : False :=
  refute_of_fast_cert cert_d20 (by decide) c hbool h0 h1

def cert_d21 : DualCert :=
  { n := 218, d := 21, p0 := 1, q0 := 2, denSig := 256,
    sig := [-256, 256, 256, -256, 256, -256, -256, 256, 256, -256, -256, 222, 256, 256, 256, -256, -256, 239, 256, 256, -256],
    denW := 19131046149600412746729750729971942344691264872757704049801403119522133404182118400000,
    weights := [(0, -28059968406899071195706160323148507663001908023547206573186448083320767142837591279944), (1, 88316796173318916840208904480395353549193297181290710998970861989818938146841756353280), (2, -73184190183984526819833785418898978458582255670171491986655853208355143678058645819600), (6, 17514150711512140203776135185893124402786073306512075537519057154752525661642522355750), (13, -6730908169349800086385889799062034900638711107517351044411840749375282565086973428900), (23, 3382774307883489440219615481649888453042751092689356820993563831814727754916629071575), (35, -1887517998778732674247910442288450942176135782265555698405505060892220497443605784475), (50, 966991576890348603398127486200809012727151735577434628346818363879214277282089369096), (68, -447971510920748607612609315619129550204738500002482195205631262997442914942950208306), (91, 123868165679915851199453469910018862230473185048192877744107655951266836115189946660), (92, 58637089104529134109477712917881189663667764851112435604731435837535181405334097500), (126, -108572360729010114916305214233205381602590940309767871130958905847202578338727295780), (127, -20394027022769554033307231520155051071265535299274203387164812721207160987155767900), (149, 23497403229217925856053715140272871067642334053078387945187492711177676984692500000), (150, 170757332747646565168805421583280737580760038237563771333828678081647886361396531598), (168, -271697925782614174280068884195288719609195294422527424990611425744705250293362051512), (183, 334910259291417180492542909226221090770282667179923041786654768879137511877071624325), (195, -360944752384589603255811229188578339363346648237074547849194918342138075358912729225), (205, 369244809064078945240394576478453200036299834475526804966555339596324943190613261700), (212, -384465786373041753951311902687492519617550179308397102529566859326992958408083716250), (216, 314070238291412871648895422447361399844235424442908900085884802537247976113666633840), (218, -119066944788208977095246101000843243074936883276755557544476226936641030974953663432)] }

/-- Exact kernel-verified bound: no degree-≤ `21` Boolean function on `{0,1}^218` is fully sensitive at `0` (`bs(f) ≤ 217`). -/
theorem bs_deg21_le_217 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 218, evalPoly 218 21 c x = 0 ∨ evalPoly 218 21 c x = 1)
    (h0 : ∀ x ∈ allBits 218, popcount x = 0 → evalPoly 218 21 c x = 0)
    (h1 : ∀ x ∈ allBits 218, popcount x = 1 → evalPoly 218 21 c x = 1) : False :=
  refute_of_fast_cert cert_d21 (by decide) c hbool h0 h1

def cert_d22 : DualCert :=
  { n := 239, d := 22, p0 := 1, q0 := 2, denSig := 256,
    sig := [-256, -256, 256, 256, -256, -256, -103, -256, 256, 256, -256, -256, 187, 205, 256, 256, -256, -256, 256, 256, 256, -256],
    denW := 27265308625173268183960670203423853924226242100510789912664403793661129236519321600000,
    weights := [(0, -41417320537872087090689931457488790817169943131265170198402403621912377839383713600000), (1, 130377326376475075623742026131157261932805240112967431172777804116649901099251608997760), (2, -108052575021810970463876932901653511356308869433501549406026393083039986148577740700000), (6, 25869673856850784380468910145550003039810365628591598735651339216503725323601194488000), (13, -9943584867367086496394843361865600461640637272767060759920539550266713527527550392656), (23, 4985772076047108313324615209942362678614584841502747961813608839205403176125974546612), (35, -2733841780231172130002778436677215012313043952184821715464988269886234063919415906250), (51, 1446385726840353062402007190505437962704291124040061380792706463570765083323240542255), (69, -800305442387178648585719248143753258701638615668727403021897357033004993469080360000), (91, 400346869621350487369259840669947421660106860092268197065927774441859537160556920680), (118, -8833682528580665572624593969944314060187062257810036887846052335009355059625569600), (119, -224021189530911177044782674934611954117187252599049961490622605636644188580903602500), (147, 10874847246118840860937216884882786428726198135810745706848073219932893489985421875), (148, 227778254483229207779758892020761265046841814724982277813294870568025704161757311488), (170, -318540745471708252978845975267112131127869684386905623431444698318097040286892400000), (188, 382074273524947577772366453934206318144980588200962119634837583266990171732220995072), (204, -448212625215805355765123814465192604522756277618349709581195607254695339420198400000), (216, 494082262960581703006610721494664220488678669711083312951309062313357235669761272320), (226, -506869165303400876808401847312716939799679151596346316647818855023293252675147236640), (233, 521290539188538188633951960089919366909167078963388561933020769245678172398525065600), (237, -379516490165787455422793147600652240599905145441660696768443127396757108529417350000), (238, -70594279880707036040111062598122970986712169805635541631496885173521181177497094016), (239, 188610744527308263822444759727777068735446232162752903134392944290695641692357050000)] }

/-- Exact kernel-verified bound: no degree-≤ `22` Boolean function on `{0,1}^239` is fully sensitive at `0` (`bs(f) ≤ 238`). -/
theorem bs_deg22_le_238 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 239, evalPoly 239 22 c x = 0 ∨ evalPoly 239 22 c x = 1)
    (h0 : ∀ x ∈ allBits 239, popcount x = 0 → evalPoly 239 22 c x = 0)
    (h1 : ∀ x ∈ allBits 239, popcount x = 1 → evalPoly 239 22 c x = 1) : False :=
  refute_of_fast_cert cert_d22 (by decide) c hbool h0 h1

def cert_d23 : DualCert :=
  { n := 261, d := 23, p0 := 1, q0 := 2, denSig := 256,
    sig := [256, -256, -256, 256, 256, 256, -256, -256, -256, 256, 256, -256, -256, 89, 142, 256, 256, -256, -256, 160, 256, 256, -256],
    denW := 1498589940720402446490190564665037962326179988664243904186972964332481267478262972416000000,
    weights := [(0, -2494066204852896964797367797676286772106573554686833961419116237009504073766186965222468800), (1, 7861021177850847975595425695941214221279988667748323172608917642780570951879586323214635520), (2, -6523331868985295048922219922163502866618645171171211861775170066239329031372817486792656250), (6, 1570099957610007920420424379879785078104376530123525554539081418575995505308640983672928000), (13, -609596893516505371542310689344349384013952145177653091927764402868390096335290796779200000), (23, 310777092014362356201078461858478455282808014628303923795249883604462502187420201160800000), (35, -174689695362536303836822648074775832561362815772777598914829509973570986688580597337743318), (51, 96700964713755957194464060209749742936924726219700091761967283284718154297935635083832835), (69, -58004447076064799050487174678743986937501226569760300008199613588493656411487009665000000), (90, 32022676289183526906024739770208121879715442530509687724621695631997309515014639539629280), (115, -3675722668888730146255121543980641563353235476729987481957853211370964712148800894253355), (116, -14038597864014180350474781540983734242630414155132498043726918151377425796972719273280000), (145, 11579815127108309433079856576431977411573673831967738658322396732495692431612466779174400), (146, 2066259684427875012871548056118794710562922720855289450083427685589363887333678900622225), (171, -15502864474006945219620713377417852739517926849981932873235745048916030061567342646685600), (192, 18690822079934066300610069838871715208493457181900320475251683012618401222782417555000000), (210, -20682637123076544510369828905659646726964436238741094977491667735160507142667210876346009), (226, 23365820878489803236985050969155630653235478847781951077896585957976907265715616617316770), (238, -25315774135181383364631519907564713336198736829539419627753697718206993923423782656800000), (248, 25725703841361309697576247664668033290792662415441946753938545874990378150681805275200000), (255, -26368745329751755687788983618285321389713726270038000016195549203645529320603622955756800), (259, 19446152575558881399091925711835835991577428274638998840485016548739695407195785796718750), (260, 3112308340881446559176127934771419592517039466757271887745167014447502498408850291108352), (261, -9335299617701400528458983579738274106152654791306200508119485956637068520582068786776000)] }

/-- Exact kernel-verified bound: no degree-≤ `23` Boolean function on `{0,1}^261` is fully sensitive at `0` (`bs(f) ≤ 260`). -/
theorem bs_deg23_le_260 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 261, evalPoly 261 23 c x = 0 ∨ evalPoly 261 23 c x = 1)
    (h0 : ∀ x ∈ allBits 261, popcount x = 0 → evalPoly 261 23 c x = 0)
    (h1 : ∀ x ∈ allBits 261, popcount x = 1 → evalPoly 261 23 c x = 1) : False :=
  refute_of_fast_cert cert_d23 (by decide) c hbool h0 h1

def cert_d24 : DualCert :=
  { n := 284, d := 24, p0 := 1, q0 := 2, denSig := 256,
    sig := [256, 256, 256, -256, 256, 256, -256, -256, 35, -256, 256, 256, -256, -256, 112, 83, 256, 256, -256, -256, 256, 256, -256, -256],
    denW := 36844833107333826001217437657542623931222492557081010577624725720997266923210852641754172241710110569268840906750951424000,
    weights := [(0, -67344366608401116505467184968399749376046499063239410778968592625689855560492707723948046017763744521134437045310740480000), (1, 212255540640030219312489321607533848033482127627111624222824941045502498974967527855836741347898577648977480259145408099200), (2, -176132512535473035438624634820011895130427714038501228650599098010477967697566150960595938267971518808606282159097748511875), (6, 42392982013480731302202768425386334650011069494728743958664317671653674255588359159402860280324020361479064889520972760000), (13, -16465791016704272881789412806208347354293963572950969791052625568142227406003235434825545440916880356698031554283171590400), (23, 8410027518304909273584553982523031812822434649374939981472617503841417560045748322945701247724230187747812368232865529760), (35, -4752000418910378605468274460237817015997240788799396087215047716226230819468374376855829337865223535186121741983700416000), (51, 2669759432491581927873086282198807736560367285535722386575248527469630369826837847292301048350596329396207420910492812800), (69, -1658397253094202775163511467398145779497118588405677532205032894521290883974794751115317442864139685549650169467888244448), (89, 70181903229999973397210042754946848896443536947900561265563501457496876832365675233398336067078032535550441889755151760), (90, 925237315947367544056528562603549621878093058664665758040382010099137883829916571053781448293076481417480930415744151475), (114, -598242948819831600777278600540419531928502653722830905605710099297770140247462383420851838856095792687768763827690493460), (142, 358309026205712822939378687222961939578412505110898772497223603104594363244357773378197219085352648056691276092877520000), (143, 66553797220145295045162873301069681866707123986827679670041603717307139683249326205363818455235817319193647888170209200), (170, -427697431121108858937982390328920604635426139674225088776823700430030529429056588182900281552708198023732070744546638500), (194, 503436635810331637142791268392709546211801626378113461362130597502670109983576018267952194362964076809443019773027336023), (215, -586543610119687835331243035464678219765959693476152165162135077994368662865145610449929353219105285167634992260366045600), (233, 645854030678678757174219869504919515860471580310787739254948937232916099474407511004605670305124762577930278356758842400), (248, -66682388100898447520546426062135714874967026803700668147471067846988785582615259140176497979102055657446441628688629760), (249, -657836065417264574903028392139541932794805065140214683977497917189457477010213689172933862169270677857664025113947217200), (261, 783944136433544799833252010808503989048944217744803791730696445808910296661686346403803575331550654852232198242882988000), (271, -805820022216711417437197925730518575153912473762117361193721145231319665904254235439259459499224917157679587040810094000), (278, 841133990095879259908855615522133492364611016055973269093616267131868973182740211596173237177995147748758123728036964800), (282, -688165679101846745847124074047861591097552728120568469210416754048679462952733066761964005178851358009103912322238311375), (284, 261095537551253781620290138817213957932178110645490599662444862574064188175971461287812382460063042817707608884544307200)] }

/-- Exact kernel-verified bound: no degree-≤ `24` Boolean function on `{0,1}^284` is fully sensitive at `0` (`bs(f) ≤ 283`). -/
theorem bs_deg24_le_283 (c : List Bool → Int)
    (hbool : ∀ x ∈ allBits 284, evalPoly 284 24 c x = 0 ∨ evalPoly 284 24 c x = 1)
    (h0 : ∀ x ∈ allBits 284, popcount x = 0 → evalPoly 284 24 c x = 0)
    (h1 : ∀ x ∈ allBits 284, popcount x = 1 → evalPoly 284 24 c x = 1) : False :=
  refute_of_fast_cert cert_d24 (by decide) c hbool h0 h1

/-! ### Section 6: Exact Zero-Margin Sharpness Witnesses (`NAE_3` and Kushilevitz `h`) -/

/-- `NAE_3(x_1, x_2, x_3) = x_1 + x_2 + x_3 - x_1 x_2 - x_1 x_3 - x_2 x_3` (`n = 3, d = 2`). -/
def coeffNAE3 (T : List Bool) : Int :=
  match popcount T with
  | 1 => 1
  | 2 => -1
  | _ => 0

/-- Exact zero-margin sharpness of `NAE_3` (`n=3, d=2`): Boolean, fully sensitive at `0`,
    and attains EXACT equality `∑_{j=0}^2 psi(|S_j|, C(3, j)) = 2^2 * S_0 = 12`! -/
theorem nae3_exact_zero_margin :
    (∀ x ∈ allBits 3, evalPoly 3 2 coeffNAE3 x = 0 ∨ evalPoly 3 2 coeffNAE3 x = 1) ∧
    (∀ x ∈ allBits 3, popcount x = 0 → evalPoly 3 2 coeffNAE3 x = 0) ∧
    (∀ x ∈ allBits 3, popcount x = 1 → evalPoly 3 2 coeffNAE3 x = 1) ∧
    (psi (levelS 3 2 coeffNAE3 0).natAbs (choose 3 0) +
     psi (levelS 3 2 coeffNAE3 1).natAbs (choose 3 1) +
     psi (levelS 3 2 coeffNAE3 2).natAbs (choose 3 2) : Int) =
    ((2 ^ 2 : Nat) : Int) * levelS 3 2 coeffNAE3 0 := by
  decide

/-- Kushilevitz's degree-3, sensitivity-6 Boolean function `h` on `{0, 1}^6`:
    `h(x) = ∑ x_i - ∑_{i<j} x_i x_j + x_1 x_2 x_3 + x_2 x_3 x_4 + x_3 x_4 x_5 + x_4 x_5 x_1 + x_5 x_1 x_2
          + x_1 x_3 x_6 + x_2 x_4 x_6 + x_3 x_5 x_6 + x_4 x_1 x_6 + x_5 x_2 x_6`. -/
def isKushilevitzTriple (T : List Bool) : Bool :=
  match T with
  | [b0, b1, b2, b3, b4, b5] =>
    (b0 && b1 && b2 && !b3 && !b4 && !b5) ||
    (!b0 && b1 && b2 && b3 && !b4 && !b5) ||
    (!b0 && !b1 && b2 && b3 && b4 && !b5) ||
    (b0 && !b1 && !b2 && b3 && b4 && !b5) ||
    (b0 && b1 && !b2 && !b3 && b4 && !b5) ||
    (b0 && !b1 && b2 && !b3 && !b4 && b5) ||
    (!b0 && b1 && !b2 && b3 && !b4 && b5) ||
    (!b0 && !b1 && b2 && !b3 && b4 && b5) ||
    (b0 && !b1 && !b2 && b3 && !b4 && b5) ||
    (!b0 && b1 && !b2 && !b3 && b4 && b5)
  | _ => false

def coeffKushilevitz (T : List Bool) : Int :=
  match popcount T with
  | 1 => 1
  | 2 => -1
  | 3 => if isKushilevitzTriple T then 1 else 0
  | _ => 0

set_option maxRecDepth 16384 in
/-- Exact zero-margin sharpness of Kushilevitz's function `h` (`n=6, d=3`): Boolean on all 64 inputs,
    fully sensitive at `0` (`s(h, 0) = 6`), and attains EXACT equality
    `∑_{j=0}^3 psi(|S_j|, C(6, j)) = 2^3 * S_0 = 32`! -/
theorem kushilevitz_exact_zero_margin :
    (∀ x ∈ allBits 6, evalPoly 6 3 coeffKushilevitz x = 0 ∨ evalPoly 6 3 coeffKushilevitz x = 1) ∧
    (∀ x ∈ allBits 6, popcount x = 0 → evalPoly 6 3 coeffKushilevitz x = 0) ∧
    (∀ x ∈ allBits 6, popcount x = 1 → evalPoly 6 3 coeffKushilevitz x = 1) ∧
    (psi (levelS 6 3 coeffKushilevitz 0).natAbs (choose 6 0) +
     psi (levelS 6 3 coeffKushilevitz 1).natAbs (choose 6 1) +
     psi (levelS 6 3 coeffKushilevitz 2).natAbs (choose 6 2) +
     psi (levelS 6 3 coeffKushilevitz 3).natAbs (choose 6 3) : Int) =
    ((2 ^ 3 : Nat) : Int) * levelS 6 3 coeffKushilevitz 0 := by
  decide

end GranularParseval
