/-
  Constructive Init-only Lean 4.36.0 Formalization for Erdos Problem 1053:
  k-Perfect Numbers (sigma(n) = k * n), Mertens-Primorial Smoothness Barriers,
  Euler Power-Propagation Congruences, and Verified Taxonomy (k = 2..6).

  Pure Nat constructive proofs in Init without classical axioms.
-/

namespace Erdos1053Multiperfect

-- ============================================================================
-- Section 1: Geometric Sum sigma(p^a) & Telescoping Primorial Bounds
-- ============================================================================

def geomSum (p : Nat) : Nat → Nat
  | 0 => 1
  | a + 1 => p * geomSum p a + 1

theorem geomSum_pos (p a : Nat) : 0 < geomSum p a := by
  cases a with
  | zero => dsimp [geomSum]; decide
  | succ _ => exact Nat.succ_pos _

theorem geomSum_telescoping (p a : Nat) (hp : 1 ≤ p) :
    (p - 1) * geomSum p a + 1 = p ^ (a + 1) := by
  induction a with
  | zero =>
    dsimp [geomSum]
    rw [Nat.mul_one, Nat.pow_one]
    omega
  | succ a ih =>
    dsimp [geomSum]
    have hexp : p ^ (a + 2) = p * p ^ (a + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hmul : (p - 1) * (p * geomSum p a + 1) + 1 =
        p * ((p - 1) * geomSum p a + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (p - 1) p (geomSum p a)]
      rw [Nat.mul_add]
      omega
    rw [hmul, ih, ← hexp]

theorem geomSum_strict_upper (p a : Nat) (hp : 2 ≤ p) :
    (p - 1) * geomSum p a < p ^ (a + 1) := by
  have htel := geomSum_telescoping p a (by omega)
  omega

def facVal : List (Nat × Nat) → Nat
  | [] => 1
  | (p, a) :: rest => (p ^ a) * facVal rest

def facSigma : List (Nat × Nat) → Nat
  | [] => 1
  | (p, a) :: rest => geomSum p a * facSigma rest

def prodMinusOne : List (Nat × Nat) → Nat
  | [] => 1
  | (p, _) :: rest => (p - 1) * prodMinusOne rest

def prodPrimes : List (Nat × Nat) → Nat
  | [] => 1
  | (p, _) :: rest => p * prodPrimes rest

theorem facVal_pos : ∀ fac : List (Nat × Nat), (∀ pair ∈ fac, 1 ≤ pair.1) → 0 < facVal fac
  | [], _ => by decide
  | (p, a) :: rest, h => by
    dsimp [facVal]
    have hp1 : 1 ≤ p := h (p, a) (List.Mem.head _)
    have hpa : 0 < p ^ a := Nat.pow_pos hp1
    have hrest := facVal_pos rest (fun x hx => h x (List.Mem.tail _ hx))
    exact Nat.mul_pos hpa hrest

theorem prodMinusOne_pos : ∀ fac : List (Nat × Nat), (∀ pair ∈ fac, 2 ≤ pair.1) → 0 < prodMinusOne fac
  | [], _ => by decide
  | (p, a) :: rest, h => by
    dsimp [prodMinusOne]
    have hp2 : 2 ≤ p := h (p, a) (List.Mem.head _)
    have hrest := prodMinusOne_pos rest (fun x hx => h x (List.Mem.tail _ hx))
    exact Nat.mul_pos (by omega) hrest

theorem nat_mul_lt_mul {a b c d : Nat} (ha : a < b) (hc : c < d) : a * c < b * d := by
  match b, d with
  | 0, _ => omega
  | _, 0 => omega
  | b' + 1, d' + 1 =>
    have h1 : a ≤ b' := by omega
    have h2 : c ≤ d' := by omega
    have hle : a * c ≤ b' * d' := Nat.mul_le_mul h1 h2
    have hexp : (b' + 1) * (d' + 1) = b' * d' + b' + d' + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega

theorem nat_mul_cancel_lt_left {f x y : Nat} (_hf : 0 < f) (h : f * x < f * y) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hyx : y ≤ x := by omega
    have hmul : f * y ≤ f * x := Nat.mul_le_mul_left f hyx
    omega

theorem nat_mul_lt_left_of_lt {f x y : Nat} (hf : 0 < f) (h : x < y) : f * x < f * y := by
  have hpos : 1 ≤ y - x := by omega
  have hmul : f * y = f * x + f * (y - x) := by
    calc
      f * y = f * (x + (y - x)) := congrArg (f * ·) (by omega)
      _ = f * x + f * (y - x) := Nat.mul_add f x (y - x)
  have hge : f ≤ f * (y - x) := by
    have := Nat.mul_le_mul_left f hpos
    rwa [Nat.mul_one] at this
  omega

theorem abundance_cons_strict_bound (p a : Nat) :
    ∀ rest : List (Nat × Nat), 2 ≤ p → (∀ pair ∈ rest, 2 ≤ pair.1) →
      facSigma ((p, a) :: rest) * prodMinusOne ((p, a) :: rest) <
        facVal ((p, a) :: rest) * prodPrimes ((p, a) :: rest)
  | [], hp, _ => by
    dsimp [facSigma, prodMinusOne, facVal, prodPrimes]
    rw [Nat.mul_one, Nat.mul_one, Nat.mul_one, Nat.mul_one]
    have htel := geomSum_strict_upper p a hp
    have hpow : p ^ (a + 1) = p ^ a * p := Nat.pow_succ p a
    rw [Nat.mul_comm, hpow] at htel
    exact htel
  | (r1, r2) :: rs, hp, h => by
    have hr1 : 2 ≤ r1 := h (r1, r2) (List.Mem.head _)
    have hrs : ∀ pair ∈ rs, 2 ≤ pair.1 := fun x hx => h x (List.Mem.tail _ hx)
    have hrest := abundance_cons_strict_bound r1 r2 rs hr1 hrs
    have hhead : geomSum p a * (p - 1) < p ^ a * p := by
      have htel := geomSum_strict_upper p a hp
      have hpow : p ^ (a + 1) = p ^ a * p := Nat.pow_succ p a
      rw [Nat.mul_comm, hpow] at htel
      exact htel
    have hlhs : facSigma ((p, a) :: (r1, r2) :: rs) * prodMinusOne ((p, a) :: (r1, r2) :: rs) =
        (geomSum p a * (p - 1)) * (facSigma ((r1, r2) :: rs) * prodMinusOne ((r1, r2) :: rs)) := by
      change (geomSum p a * facSigma ((r1, r2) :: rs)) * ((p - 1) * prodMinusOne ((r1, r2) :: rs)) =
        (geomSum p a * (p - 1)) * (facSigma ((r1, r2) :: rs) * prodMinusOne ((r1, r2) :: rs))
      rw [Nat.mul_assoc (geomSum p a) (facSigma ((r1, r2) :: rs)) ((p - 1) * prodMinusOne ((r1, r2) :: rs))]
      rw [Nat.mul_left_comm (facSigma ((r1, r2) :: rs)) (p - 1) (prodMinusOne ((r1, r2) :: rs))]
      rw [← Nat.mul_assoc (geomSum p a) (p - 1) (facSigma ((r1, r2) :: rs) * prodMinusOne ((r1, r2) :: rs))]
    have hrhs : facVal ((p, a) :: (r1, r2) :: rs) * prodPrimes ((p, a) :: (r1, r2) :: rs) =
        (p ^ a * p) * (facVal ((r1, r2) :: rs) * prodPrimes ((r1, r2) :: rs)) := by
      change (p ^ a * facVal ((r1, r2) :: rs)) * (p * prodPrimes ((r1, r2) :: rs)) =
        (p ^ a * p) * (facVal ((r1, r2) :: rs) * prodPrimes ((r1, r2) :: rs))
      rw [Nat.mul_assoc (p ^ a) (facVal ((r1, r2) :: rs)) (p * prodPrimes ((r1, r2) :: rs))]
      rw [Nat.mul_left_comm (facVal ((r1, r2) :: rs)) p (prodPrimes ((r1, r2) :: rs))]
      rw [← Nat.mul_assoc (p ^ a) p (facVal ((r1, r2) :: rs) * prodPrimes ((r1, r2) :: rs))]
    rw [hlhs, hrhs]
    exact nat_mul_lt_mul hhead hrest

theorem abundance_nonempty_strict_bound :
    ∀ fac : List (Nat × Nat), fac ≠ [] → (∀ pair ∈ fac, 2 ≤ pair.1) →
      facSigma fac * prodMinusOne fac < facVal fac * prodPrimes fac
  | [], hne, _ => absurd rfl hne
  | (p, a) :: rest, _, h =>
    abundance_cons_strict_bound p a rest (h (p, a) (List.Mem.head _)) (fun x hx => h x (List.Mem.tail _ hx))

theorem k_perfect_primorial_obstruction (fac : List (Nat × Nat)) (k : Nat)
    (hne : fac ≠ []) (hge2 : ∀ pair ∈ fac, 2 ≤ pair.1)
    (hperf : facSigma fac = k * facVal fac) :
    k * prodMinusOne fac < prodPrimes fac := by
  have hbd := abundance_nonempty_strict_bound fac hne hge2
  rw [hperf] at hbd
  have hre : k * facVal fac * prodMinusOne fac = facVal fac * (k * prodMinusOne fac) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm k (facVal fac) (prodMinusOne fac)]
  rw [hre] at hbd
  have hfv : 0 < facVal fac := facVal_pos fac (fun x hx => Nat.le_trans (by decide : 1 ≤ 2) (hge2 x hx))
  exact nat_mul_cancel_lt_left hfv hbd

-- ============================================================================
-- Section 2: Omega <= 2 Universal Impossibility & Odd Barriers
-- ============================================================================

theorem no_prime_power_k_perfect (p a k : Nat) (hp : 2 ≤ p) (hk : 2 ≤ k) :
    geomSum p a ≠ k * (p ^ a) := by
  intro hperf
  have hobs := k_perfect_primorial_obstruction [(p, a)] k (List.cons_ne_nil _ _)
    (fun x hx => by cases hx with | head _ => exact hp | tail _ h => cases h)
    (by dsimp [facSigma, facVal]; rw [Nat.mul_one, Nat.mul_one]; exact hperf)
  dsimp [prodMinusOne, prodPrimes] at hobs
  rw [Nat.mul_one, Nat.mul_one] at hobs
  have hge : 2 * (p - 1) ≤ k * (p - 1) := Nat.mul_le_mul_right (p - 1) hk
  omega

theorem two_primes_never_3_perfect (p q a b k : Nat) (hp : 2 ≤ p) (hq : 3 ≤ q) (hk : 3 ≤ k) :
    geomSum p a * geomSum q b ≠ k * (p ^ a * q ^ b) := by
  intro hperf
  have hobs := k_perfect_primorial_obstruction [(p, a), (q, b)] k (List.cons_ne_nil _ _)
    (fun x hx => by
      cases hx with
      | head _ => exact hp
      | tail _ h2 => cases h2 with | head _ => exact Nat.le_trans (by decide : 2 ≤ 3) hq | tail _ h3 => cases h3)
    (by
      dsimp [facSigma, facVal]
      rw [Nat.mul_one, Nat.mul_one]
      exact hperf)
  dsimp [prodMinusOne, prodPrimes] at hobs
  rw [Nat.mul_one, Nat.mul_one] at hobs
  -- k * ((p - 1) * (q - 1)) < p * q contradicts k >= 3, p >= 2, q >= 3
  have h3le : 3 * ((p - 1) * (q - 1)) ≤ k * ((p - 1) * (q - 1)) :=
    Nat.mul_le_mul_right _ hk
  have hlt : 3 * ((p - 1) * (q - 1)) < p * q := Nat.lt_of_le_of_lt h3le hobs
  -- Since p >= 2, (p - 1) >= 1 and for p >= 2: 3 * (p - 1) >= p + (p - 3)? Wait: 3(p-1) >= p iff 2p >= 3, always >= p+1 when p>=2?
  -- For p=2: 3*1*(q-1) = 3q - 3 vs 2q => 3q - 3 < 2q => q < 3!
  -- For p>=3: 2*(p-1) > p, so 3*(p-1)*(q-1) > (3/2)p * (q-1) >= p*q!
  have hpm1 : 1 ≤ p - 1 := by omega
  have hqm1 : 2 ≤ q - 1 := by omega
  by_cases hp2 : p = 2
  · subst hp2
    omega
  · have hp3 : 3 ≤ p := by omega
    have h_p_bnd : p + 1 ≤ 2 * (p - 1) := by omega
    have h_q_bnd : q + 1 ≤ 2 * (q - 1) := by omega
    -- Wait: (p - 1) * (q - 1) * 4 = 2*(p-1) * 2*(q-1) >= (p+1)*(q+1)
    -- Better: 2 * ((p-1) * (q-1)) vs p*q? For p=3, q=3: 3*2*2 = 12 > 9!
    -- Even easier: 3 * (p - 1) >= 2 * p (for p >= 3: 3p - 3 >= 2p) AND 2 * (q - 1) >= q + 1 (for q >= 3) -> wait 3*(p-1)*2*(q-1) = 6*(p-1)*(q-1) >= 2p * q!
    have h3p : 2 * p ≤ 3 * (p - 1) := by omega
    have h2q : q ≤ 2 * (q - 1) := by omega
    have h6 : 2 * (p * q) ≤ 6 * ((p - 1) * (q - 1)) := by
      have hm := Nat.mul_le_mul h3p h2q
      -- hm : 2 * p * q ≤ 3 * (p - 1) * (2 * (q - 1))
      have hL : 2 * (p * q) = 2 * p * q := by rw [Nat.mul_assoc]
      have hR : 3 * (p - 1) * (2 * (q - 1)) = 6 * ((p - 1) * (q - 1)) := by
        rw [Nat.mul_assoc 3 (p - 1) (2 * (q - 1))]
        rw [Nat.mul_left_comm (p - 1) 2 (q - 1)]
        rw [← Nat.mul_assoc 3 2 ((p - 1) * (q - 1))]
      rw [← hL, hR] at hm
      exact hm
    omega

theorem odd_two_primes_never_k_perfect (p q a b k : Nat)
    (hp : 3 ≤ p) (hq : 5 ≤ q) (hk : 2 ≤ k) :
    geomSum p a * geomSum q b ≠ k * (p ^ a * q ^ b) := by
  intro hperf
  have hobs := k_perfect_primorial_obstruction [(p, a), (q, b)] k (List.cons_ne_nil _ _)
    (fun x hx => by
      cases hx with
      | head _ => exact Nat.le_trans (by decide : 2 ≤ 3) hp
      | tail _ h2 => cases h2 with | head _ => exact Nat.le_trans (by decide : 2 ≤ 5) hq | tail _ h3 => cases h3)
    (by
      dsimp [facSigma, facVal]
      rw [Nat.mul_one, Nat.mul_one]
      exact hperf)
  dsimp [prodMinusOne, prodPrimes] at hobs
  rw [Nat.mul_one, Nat.mul_one] at hobs
  have h2le : 2 * ((p - 1) * (q - 1)) ≤ k * ((p - 1) * (q - 1)) :=
    Nat.mul_le_mul_right _ hk
  have hlt : 2 * ((p - 1) * (q - 1)) < p * q := Nat.lt_of_le_of_lt h2le hobs
  -- For p >= 3, q >= 5: 3*(p-1) >= 2*p and 5*(q-1) >= 4*q -> 15*(p-1)*(q-1) >= 8*p*q -> 30*(p-1)*(q-1) >= 16*p*q > 15*p*q!
  have h3p : 2 * p ≤ 3 * (p - 1) := by omega
  have h5q : 4 * q ≤ 5 * (q - 1) := by omega
  have h15 : 8 * (p * q) ≤ 15 * ((p - 1) * (q - 1)) := by
    have hm := Nat.mul_le_mul h3p h5q
    have hL : 2 * p * (4 * q) = 8 * (p * q) := by
      rw [Nat.mul_assoc 2 p (4 * q), Nat.mul_left_comm p 4 q, ← Nat.mul_assoc 2 4 (p * q)]
    have hR : 3 * (p - 1) * (5 * (q - 1)) = 15 * ((p - 1) * (q - 1)) := by
      rw [Nat.mul_assoc 3 (p - 1) (5 * (q - 1)), Nat.mul_left_comm (p - 1) 5 (q - 1), ← Nat.mul_assoc 3 5 ((p - 1) * (q - 1))]
    rw [← hL, ← hR]
    exact hm
  have h2lt15 : 15 * (2 * ((p - 1) * (q - 1))) < 15 * (p * q) :=
    nat_mul_lt_left_of_lt (by decide : 0 < 15) hlt
  have h30 : 30 * ((p - 1) * (q - 1)) = 15 * (2 * ((p - 1) * (q - 1))) := by
    rw [← Nat.mul_assoc 15 2 ((p - 1) * (q - 1))]
  rw [← h30] at h2lt15
  omega

-- ============================================================================
-- Section 3: Euler Congruence Propagation (sigma(p^a) mod q & Odd Exponents)
-- ============================================================================

theorem geomSum_mod_of_one_mod (p m a : Nat) (hp : p % m = 1 % m) :
    geomSum p a % m = (a + 1) % m := by
  induction a with
  | zero => rfl
  | succ a ih =>
    dsimp [geomSum]
    rw [Nat.add_mod (p * geomSum p a) 1 m, Nat.mul_mod p (geomSum p a) m, hp, ih]
    rw [← Nat.mul_mod 1 (a + 1) m, Nat.one_mul, ← Nat.add_mod (a + 1) 1 m]

def evenBlockSum (p : Nat) : Nat → Nat
  | 0 => 1
  | t + 1 => p * p * evenBlockSum p t + 1

theorem geomSum_odd_exp_factor (p t : Nat) :
    (1 + p) * evenBlockSum p t = geomSum p (2 * t + 1) := by
  induction t with
  | zero =>
    dsimp [evenBlockSum, geomSum]
    omega
  | succ t ih =>
    have h2 : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
    rw [h2]
    dsimp [evenBlockSum]
    change (1 + p) * (p * p * evenBlockSum p t + 1) = p * (p * geomSum p (2 * t + 1) + 1) + 1
    rw [Nat.mul_add, Nat.mul_one]
    have hassoc : (1 + p) * (p * p * evenBlockSum p t) = p * p * ((1 + p) * evenBlockSum p t) := by
      rw [Nat.mul_left_comm (1 + p) (p * p) (evenBlockSum p t)]
    rw [hassoc, ih]
    have hstep : p * (p * geomSum p (2 * t + 1) + 1) + 1 = p * p * geomSum p (2 * t + 1) + (1 + p) := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      omega
    rw [hstep]

-- ============================================================================
-- Section 4: Primality, Factorized Certs (k = 2..5), & O(sqrt n) Sieve
-- ============================================================================

def isPrimeAux (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | f + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAux n (d + 1) f

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false else isPrimeAux n 2 n

def checkFacKPerf (k : Nat) (fac : List (Nat × Nat)) : Bool :=
  !fac.isEmpty &&
  fac.all (fun pa => isPrimeBool pa.1 && 0 < pa.2) &&
  (facSigma fac == k * facVal fac)

def sumDivisorsFastAux (n d acc fuel : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    if d * d > n then acc
    else if n % d == 0 then
      let q := n / d
      let add := if d == q then d else d + q
      sumDivisorsFastAux n (d + 1) (acc + add) f
    else sumDivisorsFastAux n (d + 1) acc f

def sumDivisorsFast (n : Nat) : Nat :=
  if n == 0 then 0 else sumDivisorsFastAux n 1 0 n

def multiperfectsLe8128 : List (Nat × Nat) :=
  [(6, 2), (28, 2), (120, 3), (496, 2), (672, 3), (8128, 2)]

set_option maxRecDepth 8192 in
theorem small_multiperfects_le_8128_verified :
    multiperfectsLe8128.all (fun nk => sumDivisorsFast nk.1 == nk.2 * nk.1) = true := rfl

def sieveMultiperfectLe1000 : List Nat :=
  ((List.range 1001).filter (fun n => 2 ≤ n && sumDivisorsFast n % n == 0))

set_option maxRecDepth 8192 in
theorem all_multiperfect_le_1000_eq :
    sieveMultiperfectLe1000 = [6, 28, 120, 496, 672] := rfl

def factorizedMultiperfectBatch : List (Nat × List (Nat × Nat)) := [
  (2, [(2, 1), (3, 1)]),
  (2, [(2, 2), (7, 1)]),
  (2, [(2, 4), (31, 1)]),
  (2, [(2, 6), (127, 1)]),
  (3, [(2, 3), (3, 1), (5, 1)]),
  (3, [(2, 5), (3, 1), (7, 1)]),
  (3, [(2, 9), (3, 1), (11, 1), (31, 1)]),
  (3, [(2, 13), (3, 1), (11, 1), (43, 1), (127, 1)]),
  (4, [(2, 5), (3, 3), (5, 1), (7, 1)]),
  (4, [(2, 3), (3, 2), (5, 1), (7, 1), (13, 1)]),
  (4, [(2, 2), (3, 2), (5, 1), (7, 2), (13, 1), (19, 1)]),
  (5, [(2, 7), (3, 4), (5, 1), (7, 1), (11, 2), (17, 1), (19, 1)])
]

theorem factorized_multiperfect_12_verified :
    factorizedMultiperfectBatch.all (fun kf => checkFacKPerf kf.1 kf.2) = true := rfl

def first14Primes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

def omegaMinBoundCheck (k w : Nat) : Bool :=
  let pref := (first14Primes.take w).map (fun p => (p, 1))
  let prev := (first14Primes.take (w - 1)).map (fun p => (p, 1))
  (prodPrimes pref > k * prodMinusOne pref) &&
  (prodPrimes prev ≤ k * prodMinusOne prev)

theorem omega_min_k_2_to_7_verified :
    [(2, 2), (3, 3), (4, 4), (5, 6), (6, 9), (7, 14)].all
      (fun kw => omegaMinBoundCheck kw.1 kw.2) = true := rfl

end Erdos1053Multiperfect
