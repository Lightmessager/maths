import Std

/-!
# Triangular numbers far from squares

Companion to the English preprint. Lean 4.19.0, standard library only.
Source of the strict inequality: Ralf Stephan's comment on OEIS A001952,
14 September 2013. See https://oeis.org/A001952.

The main claims are stephan, far_iff, near_formula, excess_iff_orbit,
sharp_iff, occurs_iff, recurs, missing_classes and residue_iff.
The last section asks Lean to report the axioms of each public theorem.

Everything is stated over `Nat`. The inequalities in `root_spec` express the
integer square root without using real arithmetic. In particular, `a n` is
the integer part of n√2 and `b n` is the integer part of n(2 + √2).
-/

namespace Beatty

/-- Integer square root, advancing the answer only when the next square fits. -/
def root : Nat → Nat
  | 0 => 0
  | x + 1 =>
      let r := root x
      if (r + 1) ^ 2 ≤ x + 1 then r + 1 else r

theorem root_spec (x : Nat) : root x ^ 2 ≤ x ∧ x < (root x + 1) ^ 2 := by
  induction x with
  | zero => decide
  | succ x ih =>
    have hlt : (root x + 1) ^ 2 < (root x + 1 + 1) ^ 2 :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
    rw [root]
    split <;> omega

theorem root_eq {x y : Nat} :
    root x = y ↔ y ^ 2 ≤ x ∧ x < (y + 1) ^ 2 := by
  constructor
  · intro h
    rw [← h]
    exact root_spec x
  · intro hy
    have hx := root_spec x
    by_cases h : y < root x
    · have h' := Nat.pow_le_pow_left (show y + 1 ≤ root x from h) 2
      omega
    · by_cases h' : root x < y
      · have h'' := Nat.pow_le_pow_left (show root x + 1 ≤ y from h') 2
        omega
      · omega

/-- OEIS A001951, including the index zero. -/
def a (n : Nat) := root (2 * n ^ 2)

/-- OEIS A001952 on positive indices. -/
def b (n : Nat) := 2 * n + a n

/-- The m-th triangular number. -/
def T (m : Nat) := m * (m + 1) / 2

/-- Absolute difference, with truncated natural subtraction on each side. -/
def dist (u v : Nat) := (u - v) + (v - u)

/-- Remainder after taking the integer square root of 2n². -/
def gap (n : Nat) := 2 * n ^ 2 - a n ^ 2

/-- Smaller of the two candidate distances. Its minimality is proved below. -/
def near (n : Nat) :=
  min (dist (T (b n)) ((n + a n) ^ 2)) (dist (T (b n)) ((n + a n + 1) ^ 2))

theorem succ_sq (m : Nat) : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

private theorem double_sq (m : Nat) : (2 * m) ^ 2 = 4 * m ^ 2 := by
  rw [Nat.mul_pow]

/-- The change of coordinates relating the two Beatty sequences. -/
theorem shift_sq (n t : Nat) :
    (2 * n + t) ^ 2 + t ^ 2 = 2 * (n + t) ^ 2 + 2 * n ^ 2 := by
  simp only [Nat.two_mul]
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm]
  omega

theorem twice_T (m : Nat) : 2 * T m = m ^ 2 + m := by
  have hp : ∃ z : Nat, m ^ 2 + m = 2 * z := by
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨z + m + 1, ?_⟩
      rw [succ_sq]
      omega
  obtain ⟨z, hz⟩ := hp
  unfold T
  rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_two]
  omega

/-- Elementary infinite descent excludes an integral square root when n > 0. -/
theorem not_twice_sq {n : Nat} (hn : 0 < n) (t : Nat) : t ^ 2 ≠ 2 * n ^ 2 := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    intro he
    let s := t / 2
    have heven : t = 2 * s := by
      by_cases h : t = 2 * s
      · exact h
      · have ho : t = 2 * s + 1 := by unfold s at *; omega
        rw [ho, succ_sq, double_sq] at he
        omega
    rw [heven, double_sq] at he
    have hp : 0 < n ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos hn hn
    have hs : 0 < s := by
      by_cases h : s = 0
      · rw [h] at he
        simp at he
        omega
      · omega
    have hlt : s < n := by
      by_cases h : n ≤ s
      · have hi := Nat.pow_le_pow_left h 2
        omega
      · omega
    exact ih s hlt hs n (by omega)

theorem a_bounds {n : Nat} (hn : 0 < n) :
    a n ^ 2 < 2 * n ^ 2 ∧ 2 * n ^ 2 < (a n + 1) ^ 2 := by
  have h : a n ^ 2 ≤ 2 * n ^ 2 ∧ 2 * n ^ 2 < (a n + 1) ^ 2 := root_spec _
  have hne := not_twice_sq hn (a n)
  omega

theorem gap_bounds {n : Nat} (hn : 0 < n) : 1 ≤ gap n ∧ gap n ≤ 2 * a n := by
  have h := a_bounds hn
  rw [succ_sq] at h
  unfold gap
  omega

/-- Both signed gaps, doubled to avoid division by two. -/
theorem neighboring_gaps {n : Nat} (hn : 0 < n) :
    2 * T (b n) = 2 * (n + a n) ^ 2 + b n + gap n ∧
    2 * (n + a n + 1) ^ 2 =
      2 * T (b n) + b n + (2 * a n + 2 - gap n) := by
  have hs : b n ^ 2 + a n ^ 2 = 2 * (n + a n) ^ 2 + 2 * n ^ 2 :=
    shift_sq n (a n)
  have ht := twice_T (b n)
  have hu := a_bounds hn
  have hv := succ_sq (n + a n)
  have hg := gap_bounds hn
  unfold gap at hg ⊢
  unfold b at hs ht ⊢
  omega

/-- The two squares in the definition of `near` really bracket the triangle. -/
theorem bracket {n : Nat} (hn : 0 < n) :
    (n + a n) ^ 2 < T (b n) ∧ T (b n) < (n + a n + 1) ^ 2 := by
  have h := neighboring_gaps hn
  have hg := gap_bounds hn
  omega

/-- Exact distance from the triangular number to its closest square. -/
theorem near_formula {n : Nat} (hn : 0 < n) :
    2 * near n = b n + min (gap n) (2 * a n + 2 - gap n) := by
  have h := neighboring_gaps hn
  have hb := bracket hn
  unfold near dist
  omega

/-- A square that attains the minimum. -/
theorem near_attained (n : Nat) : ∃ k : Nat, dist (T (b n)) (k ^ 2) = near n := by
  unfold near
  rw [Nat.min_def]
  split
  · exact ⟨n + a n, rfl⟩
  · exact ⟨n + a n + 1, rfl⟩

/-- No square, including zero, is closer. -/
theorem near_le {n : Nat} (hn : 0 < n) (k : Nat) :
    near n ≤ dist (T (b n)) (k ^ 2) := by
  have hb := bracket hn
  unfold near dist
  by_cases h : k ≤ n + a n
  · have h' := Nat.pow_le_pow_left h 2
    omega
  · have h' := Nat.pow_le_pow_left (show n + a n + 1 ≤ k by omega) 2
    omega

/-- Ralf Stephan's strict inequality in OEIS A001952. -/
theorem stephan {n : Nat} (hn : 0 < n) (k : Nat) :
    b n / 2 < dist (T (b n)) (k ^ 2) := by
  have hf := near_formula hn
  have hg := gap_bounds hn
  have hle := near_le hn k
  omega

/-- For any triangular number, the opposite weak inequality is an
    exact test of membership in the lower Beatty sequence with index k. -/
theorem close_iff (m k : Nat) : dist (T m) (k ^ 2) ≤ m / 2 ↔ a k = m := by
  unfold a dist
  rw [root_eq, succ_sq]
  have ht := twice_T m
  omega

/-- The strict inequality against every square characterizes exactly the
    upper sequence. No appeal to Beatty's partition theorem is needed. -/
theorem far_iff (m : Nat) :
    (∀ k : Nat, m / 2 < dist (T m) (k ^ 2)) ↔ ∃ n : Nat, 0 < n ∧ b n = m := by
  constructor
  · intro h
    have hmiss (k : Nat) : a k ≠ m := by
      intro ha
      exact Nat.not_le_of_lt (h k) ((close_iff m k).mpr ha)
    have hm : 0 < m := by
      have h0 : 0 ≠ m := hmiss 0
      omega
    -- Locate m² between consecutive twice-squares.
    obtain ⟨k, hlo, hhi⟩ :
        ∃ k : Nat, 2 * k ^ 2 ≤ m ^ 2 ∧ m ^ 2 < 2 * (k + 1) ^ 2 := by
      refine ⟨root (m ^ 2 / 2), ?_⟩
      have hr := root_spec (m ^ 2 / 2)
      omega
    -- The next twice-square cannot lie in [m²,(m+1)²).
    have hhi' : (m + 1) ^ 2 < 2 * (k + 1) ^ 2 := by
      have hne := not_twice_sq (show 0 < k + 1 by omega) (m + 1)
      have hex := hmiss (k + 1)
      unfold a at hex
      unfold Ne at hex
      rw [root_eq] at hex
      omega
    have hkm : k < m := by
      by_cases h' : m ≤ k
      · have hs := Nat.pow_le_pow_left h' 2
        have hp : 0 < m ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos hm hm
        omega
      · omega
    have hmk : m ≤ 2 * k := by
      by_cases h' : 2 * k < m
      · have hs := Nat.pow_le_pow_left (show 2 * (k + 1) ≤ m + 1 by omega) 2
        rw [double_sq] at hs
        omega
      · omega
    -- Invert (m,k) = (2n+t,n+t) and check the square-root inequalities.
    let n := m - k
    let t := k - n
    have hn : 0 < n := by unfold n; omega
    have hmt : 2 * n + t = m := by unfold t n; omega
    have hkt : n + t = k := by unfold t n; omega
    have hs := shift_sq n t
    rw [hmt, hkt] at hs
    have hs' := shift_sq n (t + 1)
    rw [← Nat.add_assoc, hmt, ← Nat.add_assoc n t 1, hkt] at hs'
    have ha : a n = t := by
      unfold a
      rw [root_eq]
      omega
    refine ⟨n, hn, ?_⟩
    unfold b
    rw [ha, hmt]
  · rintro ⟨n, hn, rfl⟩
    exact stephan hn

end Beatty

/-!
## Fixed excess and Pell orbits

For every r, the positive indices whose excess is at most r are precisely
the second coordinates of finitely many orbits. No real arithmetic or
asymptotic estimate is needed for this enumeration.
-/

namespace Beatty

/-- Excess above the weak threshold in Stephan's observation. -/
def excess (n : Nat) : Nat := near n - b n / 2

/-- The signed interval -2r ≤ x² - 2y² < 2r, without signed subtraction. -/
def Band (r x y : Nat) : Prop :=
  2 * y ^ 2 ≤ x ^ 2 + 2 * r ∧ x ^ 2 < 2 * y ^ 2 + 2 * r

theorem excess_pos {n : Nat} (hn : 0 < n) : 0 < excess n := by
  obtain ⟨k, hk⟩ := near_attained n
  have := stephan hn k
  unfold excess
  omega

/-- Only the two integers bracketing n√2 can be needed as witnesses. -/
theorem excess_iff_band {n r : Nat} (hn : 0 < n) :
    excess n ≤ r ↔ ∃ x : Nat, 0 < x ∧ Band r x n := by
  have ha := a_bounds hn
  have hb := gap_bounds hn
  have hh := near_formula hn
  have hs := succ_sq (a n)
  unfold gap at hb hh
  unfold excess Band
  constructor
  · intro he
    by_cases h : 2 * n ^ 2 ≤ a n ^ 2 + 2 * r
    · exact ⟨a n, by omega, by omega⟩
    · exact ⟨a n + 1, by omega, by omega⟩
  · rintro ⟨x, _, hx⟩
    by_cases h : x ≤ a n
    · have := Nat.pow_le_pow_left h 2
      omega
    · have := Nat.pow_le_pow_left (show a n + 1 ≤ x by omega) 2
      omega

/-- Multiplication by 3 + 2√2 in coordinates. -/
def step (z : Nat × Nat) : Nat × Nat :=
  (3 * z.1 + 4 * z.2, 2 * z.1 + 3 * z.2)

def orbit (z : Nat × Nat) : Nat → Nat × Nat
  | 0 => z
  | i + 1 => step (orbit z i)

/-- A positive point in the band with no strictly positive predecessor. -/
def Seed (r : Nat) (z : Nat × Nat) : Prop :=
  0 < z.1 ∧ 0 < z.2 ∧ Band r z.1 z.2 ∧
    (3 * z.1 ≤ 4 * z.2 ∨ 3 * z.2 ≤ 2 * z.1)

theorem step_identity (x y : Nat) :
    (3 * x + 4 * y) ^ 2 + 2 * y ^ 2 = 2 * (2 * x + 3 * y) ^ 2 + x ^ 2 := by
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_assoc,
    Nat.mul_left_comm, Nat.mul_comm]
  simp only [← Nat.mul_assoc]
  omega

theorem step_band (r x y : Nat) :
    Band r (3 * x + 4 * y) (2 * x + 3 * y) ↔ Band r x y := by
  unfold Band
  have := step_identity x y
  omega

/-- A finite search box for all starting points. -/
theorem seed_bounds {r x y : Nat} (h : Seed r (x, y)) :
    y ^ 2 ≤ 9 * r ∧ x ^ 2 < 20 * r := by
  change 0 < x ∧ 0 < y ∧ Band r x y ∧ (3 * x ≤ 4 * y ∨ 3 * y ≤ 2 * x) at h
  obtain ⟨_, _, ⟨hl, hu⟩, hd | hd⟩ := h <;>
    have hm := Nat.pow_le_pow_left hd 2 <;>
    rw [Nat.mul_pow, Nat.mul_pow] at hm <;> omega

theorem point_of_orbit {r : Nat} {s : Nat × Nat} (hs : Seed r s) (i : Nat) :
    0 < (orbit s i).1 ∧ 0 < (orbit s i).2 ∧
      Band r (orbit s i).1 (orbit s i).2 := by
  induction i with
  | zero => exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  | succ i ih =>
    simp only [orbit, step]
    exact ⟨by omega, by omega, (step_band _ _ _).mpr ih.2.2⟩

/-- Descent by the inverse unit terminates because the second coordinate drops. -/
theorem orbit_of_point {r x y : Nat} (hx : 0 < x) (hy : 0 < y) (h : Band r x y) :
    ∃ s i, Seed r s ∧ orbit s i = (x, y) := by
  induction y using Nat.strongRecOn generalizing x with
  | ind y ih =>
    by_cases hs : 3 * x ≤ 4 * y ∨ 3 * y ≤ 2 * x
    · exact ⟨(x, y), 0, ⟨hx, hy, h, hs⟩, rfl⟩
    let u := 3 * x - 4 * y
    let v := 3 * y - 2 * x
    have hu : 3 * u + 4 * v = x := by unfold u v; omega
    have hv : 2 * u + 3 * v = y := by unfold u v; omega
    have hn : Band r u v := by
      apply (step_band r u v).mp
      rw [hu, hv]
      exact h
    obtain ⟨s, i, hseed, he⟩ := ih v (by unfold v; omega) (by unfold u; omega)
      (by unfold v; omega) hn
    refine ⟨s, i + 1, hseed, ?_⟩
    rw [orbit, he]
    exact Prod.ext hu hv

/-- The complete description for any prescribed bound on the excess. -/
theorem excess_iff_orbit {n r : Nat} (hn : 0 < n) :
    excess n ≤ r ↔ ∃ s i, Seed r s ∧ (orbit s i).2 = n := by
  rw [excess_iff_band hn]
  constructor
  · rintro ⟨x, hx, hh⟩
    obtain ⟨s, i, hs, he⟩ := orbit_of_point hx hn hh
    exact ⟨s, i, hs, congrArg Prod.snd he⟩
  · rintro ⟨s, i, hs, rfl⟩
    have h := point_of_orbit hs i
    exact ⟨_, h.1, h.2.2⟩

theorem seed_one (s : Nat × Nat) :
    Seed 1 s ↔ s = (1, 1) ∨ s = (3, 2) ∨ s = (4, 3) := by
  rcases s with ⟨x, y⟩
  constructor
  · intro hs
    obtain ⟨hy, hx⟩ := seed_bounds hs
    have h1 : 0 < x := hs.1
    have h2 : 0 < y := hs.2.1
    have h3 : x ≤ 4 := by
      apply Nat.le_of_not_gt
      intro hg
      have he : 25 ≤ x ^ 2 := Nat.pow_le_pow_left (show 5 ≤ x from hg) 2
      omega
    have h4 : y ≤ 3 := by
      apply Nat.le_of_not_gt
      intro hg
      have he : 16 ≤ y ^ 2 := Nat.pow_le_pow_left (show 4 ≤ y from hg) 2
      omega
    have px : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    have py : y = 1 ∨ y = 2 ∨ y = 3 := by omega
    rcases px with rfl|rfl|rfl|rfl <;> rcases py with rfl|rfl|rfl <;>
      simp [Seed, Band] at hs ⊢
  · rintro (he|he|he) <;> rw [he] <;> simp [Seed, Band]

/-- Exact equality cases, with no search cutoff on the index. -/
theorem sharp_iff {n : Nat} (hn : 0 < n) :
    near n = b n / 2 + 1 ↔
      ∃ s i, (s = (1, 1) ∨ s = (3, 2) ∨ s = (4, 3)) ∧ (orbit s i).2 = n := by
  have hp := excess_pos hn
  have he : near n = b n / 2 + 1 ↔ excess n ≤ 1 := by
    unfold excess at *
    omega
  rw [he, excess_iff_orbit hn]
  simp only [seed_one]

theorem orbit_grows {r : Nat} {s : Nat × Nat} (hs : Seed r s) (i : Nat) :
    i < (orbit s i).2 := by
  induction i with
  | zero => exact hs.2.1
  | succ i ih =>
    simp only [orbit, step]
    omega

theorem sharp_unbounded (N : Nat) :
    ∃ n : Nat, N < n ∧ near n = b n / 2 + 1 := by
  have hs : Seed 1 (1, 1) := (seed_one _).mpr (Or.inl rfl)
  have h := orbit_grows hs N
  exact ⟨_, h, (sharp_iff (by omega)).mpr ⟨_, N, (seed_one _).mp hs, rfl⟩⟩

end Beatty

/-!
## Uniqueness and the range of the excess

A value e first enters the band at one of four possible norms. A point
at one of these norms forces that value of the excess on the tail of
its orbit. This also yields an exact residue classification modulo 16.
-/

namespace Beatty

theorem band_unique {r x z n : Nat} (hn : 2 * r ≤ n)
    (hx : Band r x n) (hz : Band r z n) : x = z := by
  have hsq : n ≤ n ^ 2 := by
    cases n with
    | zero => decide
    | succ m => rw [succ_sq]; omega
  have lower (w : Nat) (h : Band r w n) : n ≤ w := by
    apply Nat.le_of_not_gt
    intro hl
    have hh := Nat.pow_le_pow_left (show w + 1 ≤ n from hl) 2
    rw [succ_sq] at hh
    unfold Band at h
    omega
  have lx := lower x hx
  have lz := lower z hz
  unfold Band at hx hz
  by_cases h : x < z
  · have hh := Nat.pow_le_pow_left (show x + 1 ≤ z from h) 2
    rw [succ_sq] at hh
    omega
  by_cases h' : z < x
  · have hh := Nat.pow_le_pow_left (show z + 1 ≤ x from h') 2
    rw [succ_sq] at hh
    omega
  omega

private theorem no_seed_step {r : Nat} {s t : Nat × Nat}
    (hs : Seed r s) (ht : Seed r t) (i : Nat) : s ≠ step (orbit t i) := by
  intro he
  have hh := hs.2.2.2
  rw [he] at hh
  simp only [step] at hh
  obtain ⟨hp, hq, _⟩ := point_of_orbit ht i
  omega

private theorem cancel_step {u v : Nat × Nat} (h : step u = step v) : u = v := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [step] at h₁ h₂
  apply Prod.ext <;> omega

/-- Positive lattice points have unique orbit coordinates. -/
theorem orbit_unique {r : Nat} {s t : Nat × Nat} {i j : Nat}
    (hs : Seed r s) (ht : Seed r t) (h : orbit s i = orbit t j) :
    s = t ∧ i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨h, rfl⟩
    | succ j => exact (no_seed_step hs ht j h).elim
  | succ i ih =>
    cases j with
    | zero => exact (no_seed_step ht hs i h.symm).elim
    | succ j =>
      obtain ⟨hst, hij⟩ := ih (cancel_step h)
      exact ⟨hst, congrArg Nat.succ hij⟩

/-- Above the cutoff the second coordinate alone identifies the seed and index. -/
theorem index_unique {r : Nat} {s t : Nat × Nat} {i j : Nat}
    (hs : Seed r s) (ht : Seed r t)
    (hn : 2 * r ≤ (orbit s i).2) (h : (orbit s i).2 = (orbit t j).2) :
    s = t ∧ i = j := by
  have hb := (point_of_orbit ht j).2.2
  rw [← h] at hb
  have he := band_unique hn (point_of_orbit hs i).2.2 hb
  exact orbit_unique hs ht (Prod.ext he h)

/-- The four norm values -2e, 1 - 2e, 2e - 2, 2e - 1. -/
def Edge (e x y : Nat) : Prop :=
  x ^ 2 + 2 * e = 2 * y ^ 2 ∨ x ^ 2 + 2 * e = 2 * y ^ 2 + 1 ∨
  x ^ 2 + 2 = 2 * y ^ 2 + 2 * e ∨ x ^ 2 + 1 = 2 * y ^ 2 + 2 * e

theorem edge_iff {e x y : Nat} (he : 0 < e) :
    Edge e x y ↔ Band e x y ∧ ¬ Band (e - 1) x y := by
  unfold Edge Band
  omega

theorem edge_of_excess {n : Nat} (hn : 0 < n) :
    ∃ x : Nat, 0 < x ∧ Edge (excess n) x n := by
  have he := excess_pos hn
  obtain ⟨x, hx, hb⟩ := (excess_iff_band hn).mp (Nat.le_refl (excess n))
  refine ⟨x, hx, (edge_iff he).mpr ⟨hb, ?_⟩⟩
  intro h
  have := (excess_iff_band hn).mpr ⟨x, hx, h⟩
  omega

theorem excess_of_edge {e x n : Nat} (he : 0 < e) (hx : 0 < x)
    (h : Edge e x n) (hn : 2 * e ≤ n) : excess n = e := by
  have hn' : 0 < n := by omega
  obtain ⟨hb, hm⟩ := (edge_iff he).mp h
  have hu := (excess_iff_band hn').mpr ⟨x, hx, hb⟩
  by_cases hh : excess n ≤ e - 1
  · obtain ⟨z, _, hz⟩ := (excess_iff_band hn').mp hh
    have hz' : Band e z n := by unfold Band at hz ⊢; omega
    have hxz := band_unique hn hb hz'
    exact (hm (hxz ▸ hz)).elim
  omega

/-- A represented edge gives arbitrarily large indices with that exact value. -/
theorem repeat_edge {e x y : Nat} (he : 0 < e) (hx : 0 < x) (hy : 0 < y)
    (h : Edge e x y) (N : Nat) : ∃ n, N < n ∧ excess n = e := by
  have hall (i : Nat) : 0 < (orbit (x, y) i).1 ∧ i < (orbit (x, y) i).2 ∧
      Edge e (orbit (x, y) i).1 (orbit (x, y) i).2 := by
    induction i with
    | zero => exact ⟨hx, hy, h⟩
    | succ i ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hi := step_identity (orbit (x, y) i).1 (orbit (x, y) i).2
      simp only [orbit, step]
      unfold Edge at h3 ⊢
      omega
  obtain ⟨h1, h2, h3⟩ := hall (N + 2 * e)
  exact ⟨_, Nat.lt_of_le_of_lt (Nat.le_add_right N (2 * e)) h2,
    excess_of_edge he h1 h3 (by omega)⟩

theorem occurs_iff {e : Nat} (he : 0 < e) :
    (∃ n, 0 < n ∧ excess n = e) ↔ ∃ x y, 0 < x ∧ 0 < y ∧ Edge e x y := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨x, hx, h⟩ := edge_of_excess hn
    exact ⟨x, n, hx, hn, h⟩
  · rintro ⟨x, y, hx, hy, h⟩
    exact repeat_edge he hx hy h 0

theorem recurs {n : Nat} (hn : 0 < n) (N : Nat) :
    ∃ m, N < m ∧ excess m = excess n := by
  obtain ⟨x, hx, h⟩ := edge_of_excess hn
  exact repeat_edge (excess_pos hn) hx hn h N

end Beatty

/-! ## Residues of the excess modulo 16 -/

namespace Beatty

private def SquareClass (z : Nat) : Prop :=
  z = 0 ∨ z = 1 ∨ z = 4 ∨ z = 9 ∨ z = 16 ∨ z = 17 ∨ z = 25

private theorem square_residue (x : Nat) : SquareClass (x ^ 2 % 32) := by
  have table : ∀ i : Fin 32, SquareClass (i.val ^ 2 % 32) := by
    unfold SquareClass
    decide
  rw [Nat.pow_two, Nat.mul_mod]
  simpa only [Nat.pow_two] using table ⟨x % 32, Nat.mod_lt _ (by decide)⟩

private theorem forbidden (x y : Nat) :
    ¬ (x ^ 2 % 32 = (2 * y ^ 2 + 10) % 32 ∨ x ^ 2 % 32 = (2 * y ^ 2 + 11) % 32 ∨
       x ^ 2 % 32 = (2 * y ^ 2 + 20) % 32 ∨ x ^ 2 % 32 = (2 * y ^ 2 + 21) % 32) := by
  have hx := square_residue x
  have hy := square_residue y
  unfold SquareClass at hx hy
  omega

theorem missing_classes {n : Nat} (hn : 0 < n) :
    excess n % 16 ≠ 6 ∧ excess n % 16 ≠ 11 := by
  obtain ⟨x, _, hh⟩ := edge_of_excess hn
  have := forbidden x n
  unfold Edge at hh
  omega

/-- One norm witness per permitted residue (using e = 16 for residue zero). -/
private theorem witnesses {e : Nat} (hl : 1 ≤ e) (hu : e ≤ 16)
    (h6 : e ≠ 6) (h11 : e ≠ 11) :
    ∃ x y, 0 < x ∧ 0 < y ∧ Edge e x y := by
  have h : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 7 ∨ e = 8 ∨
      e = 9 ∨ e = 10 ∨ e = 12 ∨ e = 13 ∨ e = 14 ∨ e = 15 ∨ e = 16 := by omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
  · exact ⟨1, 1, by decide, by decide, by simp [Edge]⟩
  · exact ⟨2, 1, by decide, by decide, by simp [Edge]⟩
  · exact ⟨6, 4, by decide, by decide, by simp [Edge]⟩
  · exact ⟨3, 1, by decide, by decide, by simp [Edge]⟩
  · exact ⟨4, 2, by decide, by decide, by simp [Edge]⟩
  · exact ⟨2, 3, by decide, by decide, by simp [Edge]⟩
  · exact ⟨4, 1, by decide, by decide, by simp [Edge]⟩
  · exact ⟨5, 2, by decide, by decide, by simp [Edge]⟩
  · exact ⟨6, 3, by decide, by decide, by simp [Edge]⟩
  · exact ⟨5, 1, by decide, by decide, by simp [Edge]⟩
  · exact ⟨5, 5, by decide, by decide, by simp [Edge]⟩
  · exact ⟨2, 4, by decide, by decide, by simp [Edge]⟩
  · exact ⟨6, 2, by decide, by decide, by simp [Edge]⟩
  · exact ⟨7, 3, by decide, by decide, by simp [Edge]⟩

/-- Every allowed residue occurs at arbitrarily large indices. -/
theorem residue_iff {c : Nat} (hc : c < 16) :
    (∀ N : Nat, ∃ n : Nat, N < n ∧ excess n % 16 = c) ↔ c ≠ 6 ∧ c ≠ 11 := by
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := h 0
    exact missing_classes hn
  · rintro ⟨h6, h11⟩ N
    let e := if c = 0 then 16 else c
    have he : 1 ≤ e ∧ e ≤ 16 ∧ e ≠ 6 ∧ e ≠ 11 ∧ e % 16 = c := by
      unfold e
      split <;> omega
    obtain ⟨x, y, hx, hy, h⟩ := witnesses he.1 he.2.1 he.2.2.1 he.2.2.2.1
    obtain ⟨n, hn, hh⟩ := repeat_edge he.1 hx hy h N
    exact ⟨n, hn, by rw [hh, he.2.2.2.2]⟩

end Beatty

/-
This section can be checked independently of any external proof service.
-/
#print axioms Beatty.root_spec
#print axioms Beatty.root_eq
#print axioms Beatty.succ_sq
#print axioms Beatty.shift_sq
#print axioms Beatty.twice_T
#print axioms Beatty.not_twice_sq
#print axioms Beatty.a_bounds
#print axioms Beatty.gap_bounds
#print axioms Beatty.neighboring_gaps
#print axioms Beatty.bracket
#print axioms Beatty.near_formula
#print axioms Beatty.near_attained
#print axioms Beatty.near_le
#print axioms Beatty.stephan
#print axioms Beatty.close_iff
#print axioms Beatty.far_iff
#print axioms Beatty.excess_pos
#print axioms Beatty.excess_iff_band
#print axioms Beatty.step_identity
#print axioms Beatty.step_band
#print axioms Beatty.seed_bounds
#print axioms Beatty.point_of_orbit
#print axioms Beatty.orbit_of_point
#print axioms Beatty.excess_iff_orbit
#print axioms Beatty.seed_one
#print axioms Beatty.sharp_iff
#print axioms Beatty.orbit_grows
#print axioms Beatty.sharp_unbounded
#print axioms Beatty.band_unique
#print axioms Beatty.orbit_unique
#print axioms Beatty.index_unique
#print axioms Beatty.edge_iff
#print axioms Beatty.edge_of_excess
#print axioms Beatty.excess_of_edge
#print axioms Beatty.repeat_edge
#print axioms Beatty.occurs_iff
#print axioms Beatty.recurs
#print axioms Beatty.missing_classes
#print axioms Beatty.residue_iff
