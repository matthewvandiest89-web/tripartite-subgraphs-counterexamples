import Mathlib

/-! # Internal edges of a vertex set in a strongly regular graph with parameters (100, 22, 0, 6)

`A` is the adjacency matrix with rational entries. `K = 20 I - 10 A + 2 J` is 100 times the projection onto the
eigenspace of `-8`. The sum of the cubes of its entries is zero, hence so is the cubic tensor of its rows. -/

namespace D3

open Finset

structure IsSRG {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → ℚ) : Prop where
  card : Fintype.card V = 100
  symm : ∀ a b, A a b = A b a
  zero_one : ∀ a b, A a b = 0 ∨ A a b = 1
  diag : ∀ a, A a a = 0
  degree : ∀ a, ∑ v, A v a = 22
  common : ∀ a b, ∑ v, A v a * A v b = (if a = b then 16 else 0) - 6 * A a b + 6

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → ℚ}

def K (A : V → V → ℚ) (v a : V) : ℚ := (if v = a then 20 else 0) - 10 * A v a + 2

theorem K_mul (h : IsSRG A) (a b : V) : ∑ v, K A v a * K A v b = 100 * K A a b := by
  have hc : ((Fintype.card V : ℕ) : ℚ) = 100 := by rw [h.card]; norm_num
  have e : ∀ v, K A v a * K A v b
      = (if v = a then 20 * K A a b else 0) + (if v = b then 20 * (2 - 10 * A b a) else 0)
        + 100 * (A v a * A v b) - 20 * A v a - 20 * A v b + 4 := by
    intro v
    unfold K
    by_cases h1 : v = a <;> by_cases h2 : v = b
    · subst h1; subst h2; simp; ring
    · subst h1; simp [h2, h.diag]; ring
    · subst h2; simp [h1, h.diag]; ring
    · simp [h1, h2]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h.common, h.degree,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  unfold K
  rw [h.symm b a]
  split_ifs <;> ring

theorem K_cube (h : IsSRG A) (a : V) : ∑ v, K A v a ^ 3 = 0 := by
  have hc : ((Fintype.card V : ℕ) : ℚ) = 100 := by rw [h.card]; norm_num
  have e : ∀ v, K A v a ^ 3 = (if v = a then 10640 else 0) - 520 * A v a + 8 := by
    intro v
    unfold K
    by_cases h1 : v = a
    · subst h1; simp [h.diag]; norm_num
    · rcases h.zero_one v a with h2 | h2 <;> simp [h1, h2] <;> norm_num
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h.degree,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  norm_num

/-- The cubic tensor of the rows of `K` vanishes. -/
theorem tensor (h : IsSRG A) (a b c : V) : ∑ v, K A v a * K A v b * K A v c = 0 := by
  have hs : ∀ v w, K A v w = K A w v := fun v w => by
    unfold K
    rw [h.symm v w, if_congr (eq_comm (a := v) (b := w)) rfl rfl]
  have row : ∀ v w, ∑ a, K A v a * K A w a = 100 * K A v w := fun v w => by
    rw [← K_mul h v w]
    exact Finset.sum_congr rfl fun a _ => by rw [hs v a, hs w a]
  have total : ∑ t : V × V × V, (∑ v, K A v t.1 * K A v t.2.1 * K A v t.2.2) ^ 2 = 0 := by
    calc _ = ∑ t : V × V × V, ∑ v, ∑ w,
            (K A v t.1 * K A w t.1) * ((K A v t.2.1 * K A w t.2.1) * (K A v t.2.2 * K A w t.2.2)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [pow_two, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ v, ∑ w, ∑ t : V × V × V,
            (K A v t.1 * K A w t.1) * ((K A v t.2.1 * K A w t.2.1) * (K A v t.2.2 * K A w t.2.2)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ v, ∑ w, (100 * K A v w) ^ 3 := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
          simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, row]
          ring
      _ = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun w _ => ?_
          simp only [mul_pow, ← Finset.mul_sum, K_cube h, mul_zero]
  have n := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).1 total (a, b, c) (mem_univ _)
  exact pow_eq_zero_iff two_ne_zero |>.1 n

theorem cubic (h : IsSRG A) (x : V → ℚ) : ∑ v, (∑ a, K A v a * x a) ^ 3 = 0 := by
  have e : ∀ v, (∑ a, K A v a * x a) ^ 3
      = ∑ a, ∑ b, ∑ c, x a * x b * x c * (K A v a * K A v b * K A v c) := by
    intro v
    rw [pow_succ, pow_two, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [← Finset.mul_sum, tensor h, mul_zero]

/-- A lower bound, affine in the size `s`, for the number `E / 2` of edges inside a set with indicator `x`. -/
theorem internal (h : IsSRG A) (x : V → ℚ) (hx : ∀ v, x v = 0 ∨ x v = 1) :
    50 * (3281 * (∑ v, x v) / 100 - 835) / 144 ≤ ∑ v, x v * ∑ a, A v a * x a := by
  set d : V → ℚ := fun v => ∑ a, A v a * x a with hd
  set s := ∑ v, x v with hs
  set E := ∑ v, x v * d v with hE
  have hc : ((Fintype.card V : ℕ) : ℚ) = 100 := by rw [h.card]; norm_num
  have x2 : ∀ v, x v ^ 2 = x v := fun v => by rcases hx v with h | h <;> simp [h]
  have x0 : ∀ v, 0 ≤ x v := fun v => by rcases hx v with h | h <;> simp [h]
  have x1 : ∀ v, x v ≤ 1 := fun v => by rcases hx v with h | h <;> simp [h]
  have A0 : ∀ a b, 0 ≤ A a b := fun a b => by rcases h.zero_one a b with h | h <;> simp [h]
  have s0 : 0 ≤ s := Finset.sum_nonneg fun v _ => x0 v
  have s1 : s ≤ 100 := by
    calc s ≤ ∑ _v : V, (1 : ℚ) := Finset.sum_le_sum fun v _ => x1 v
      _ = 100 := by simp [hc]
  have dle : ∀ v, d v ≤ 22 := fun v => by
    calc d v ≤ ∑ a, A v a := Finset.sum_le_sum fun a _ => by nlinarith [A0 v a, x1 a]
      _ = ∑ a, A a v := Finset.sum_congr rfl fun a _ => h.symm _ _
      _ = 22 := h.degree v
  have sd : ∑ v, d v = 22 * s := by
    simp only [hd]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, h.degree, hs, Finset.mul_sum]
  have sd2 : ∑ v, d v ^ 2 = 16 * s - 6 * E + 6 * s ^ 2 := by
    have e1 : ∑ v, d v ^ 2 = ∑ a, ∑ b, x a * x b * ∑ v, A v a * A v b := by
      simp only [hd, pow_two, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e1]
    have e2 : ∀ a, ∑ b, x a * x b * ∑ v, A v a * A v b = 16 * x a - 6 * (x a * d a) + 6 * (x a * s) := by
      intro a
      have : ∀ b, x a * x b * ∑ v, A v a * A v b
          = (if a = b then 16 * x a ^ 2 else 0) - 6 * (x a * (A a b * x b)) + 6 * (x a * x b) := by
        intro b
        rw [h.common]
        by_cases hab : a = b
        · subst hab; simp; ring
        · simp [hab]; ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, x2]
      rfl
    simp only [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have Kx : ∀ v, ∑ a, K A v a * x a = 20 * x v - 10 * d v + 2 * s := by
    intro v
    have : ∀ a, K A v a * x a = (if v = a then 20 * x v else 0) - 10 * (A v a * x a) + 2 * x a := by
      intro a
      unfold K
      by_cases hab : v = a
      · subst hab; simp; ring
      · simp [hab]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rfl
  set X := ∑ v, x v * d v ^ 2 with hX
  set T := ∑ v, d v ^ 3 with hT
  -- the cubic identity in terms of the moments
  have c1 := cubic h x
  simp only [Kx] at c1
  have c2 : ∀ v, (20 * x v - 10 * d v + 2 * s) ^ 3 = -1000 * d v ^ 3 + 6000 * (x v * d v ^ 2)
      + 600 * s * d v ^ 2 + (-12000 - 2400 * s) * (x v * d v) - 120 * s ^ 2 * d v
      + (8000 + 2400 * s + 240 * s ^ 2) * x v + 8 * s ^ 3 := by
    intro v; rcases hx v with h | h <;> rw [h] <;> ring
  simp only [c2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hc, sd, sd2] at c1
  -- the two positive sums
  have p1 : 0 ≤ ∑ v, (22 - d v + 22 * x v) * (80 * x v + 10 * d v - 3 * s) ^ 2 :=
    Finset.sum_nonneg fun v _ => mul_nonneg (by linarith [dle v, x0 v]) (sq_nonneg _)
  have p2 : 0 ≤ ∑ v, (80 * x v + 10 * d v - 3 * s) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have e1 : ∀ v, (22 - d v + 22 * x v) * (80 * x v + 10 * d v - 3 * s) ^ 2
      = -100 * d v ^ 3 + 600 * (x v * d v ^ 2) + (2200 + 60 * s) * d v ^ 2
        + (64000 - 840 * s + 0) * (x v * d v) + (-1320 * s - 9 * s ^ 2) * d v
        + (281600 - 21120 * s + 198 * s ^ 2) * x v + 198 * s ^ 2 := by
    intro v; rcases hx v with h | h <;> rw [h] <;> ring
  have e2 : ∀ v, (80 * x v + 10 * d v - 3 * s) ^ 2
      = 100 * d v ^ 2 + 1600 * (x v * d v) - 60 * s * d v + (6400 - 480 * s) * x v + 9 * s ^ 2 := by
    intro v; rcases hx v with h | h <;> rw [h] <;> ring
  simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hc, sd, sd2] at p1
  simp only [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hc, sd, sd2] at p2
  rcases le_total s 50 with h50 | h50
  · have q := mul_nonneg (sq_nonneg (3 * s - 100)) (by linarith : (0 : ℚ) ≤ 217100 - 2560 * s)
    have pos : (0 : ℚ) < 52000 - 600 * s := by linarith
    refine le_of_mul_le_mul_left ?_ pos
    linarith
  · nlinarith


end D3
